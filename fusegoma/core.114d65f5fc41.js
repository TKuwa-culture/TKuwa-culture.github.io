/* 伏駒将棋 V11: deterministic rules and observation-based beliefs.
 * Side 0 is the human (bottom, moves upward); side 1 is the AI.
 * Types: 1 pawn, 2 gold, 3 king, 4 promoted pawn, 5 silver, 6 knight, 7 lance.
 * Legacy hands use six slots; the range set uses eight slots.
 * Types 8/9/10: promoted silver/knight/lance. V11 promotion is optional.
 * A drop uses [N - 1 + type, destination]. No DOM or engine dependency.
 */
'use strict';

class FuseGame {
  constructor(options = {}) { this.reset(options); }

  reset(options = {}) {
    const read = (key, fallback) => options[key] === undefined ? (this[key] === undefined ? fallback : this[key]) : options[key];
    const rows = Number(read('rows', 6));
    const pawnCount = Number(read('pawnCount', 5));
    const level = Number(read('level', 3));
    const pieceSet = read('pieceSet', 'gold-silver');
    const firstValue = read('first', 0);
    const first = firstValue === 'r' ? 'r' : Number(firstValue);
    if (![5, 6].includes(rows) || !Number.isInteger(pawnCount) || pawnCount < 2 || pawnCount > 5 || ![1, 2, 3].includes(level) || ![0, 1, 'r'].includes(first) || !['gold-silver', 'double-gold', 'range', 'range-promote'].includes(pieceSet)) {
      throw new RangeError('盤面・歩の枚数・AI設定が正しくありません。');
    }
    this.rows = rows;
    this.pawnCount = pawnCount;
    this.N = rows * 5;
    this.pieceSet = pieceSet;
    this.optionalPromotion = pieceSet === 'range-promote';
    this.handStride = this.optionalPromotion ? 11 : pieceSet === 'range' ? 8 : 6;
    this.stock = [3, 2, pieceSet === 'double-gold' ? 2 : 5, ...(this.handStride >= 8 ? [6, 7] : []), ...Array(pawnCount).fill(1)];
    this.dropTypes = [...new Set(this.stock)].filter(t => t !== 3).sort((a,b)=>a-b);
    this.level = level;
    this.first = first;
    this.goal = Boolean(read('goal', true));
    this.promotion = Boolean(read('promotion', true));
    this.reuse = Boolean(read('reuse', true));
    this.scout = Boolean(read('scout', false));
    this.b = Array(this.N).fill(null);
    this.pieces = {};
    this.phase = 'setup';
    this.turn = 0;
    this.history = [];
    this.caps = [[], []];
    this.pending = null;
    this.result = '';
    this.winner = null;
    this.last = [];
    this.counts = new Map();
    this.publicCounts = new Map();
    this.hands = [Array(this.handStride).fill(0), Array(this.handStride).fill(0)];
    this.beliefs = [[], []];
    this.nextId = 0;
    return this;
  }

  row(i) { return Math.floor(i / 5); }
  coord(i) { return 'ABCDE'[i % 5] + (this.row(i) + 1); }
  inBoard(i) { return Number.isInteger(i) && i >= 0 && i < this.N; }
  base(t) { return ({4:1,8:5,9:6,10:7})[t] || t; }
  zone(s, i) { return this.inBoard(i) && (s === 0 ? i < 10 : i >= this.N - 10); }
  goalSquare(s, i) { return this.inBoard(i) && (s === 0 ? i < 5 : i >= this.N - 5); }
  dropZone(s, t, i) {
    if (!this.inBoard(i) || !this.dropTypes.includes(t)) return false;
    if (t === 6) return !this.zone(s, i);
    if (t === 1 || t === 7) return !this.goalSquare(s, i);
    return true;
  }
  promotionType(t) { return ({1:4,5:8,6:9,7:10})[t] || t; }
  canPromote(t,s,i,j) {
    return this.optionalPromotion && this.promotion && this.promotionType(t)!==t && (this.zone(s,i)||this.zone(s,j));
  }
  promote(t,s,j,i=j,chosen=false) {
    return this.optionalPromotion ? (chosen&&this.canPromote(t,s,i,j)?this.promotionType(t):t)
      : this.promotion&&t===1&&this.zone(s,j)?4:t;
  }
  totalHand(s) { return this.dropTypes.reduce((n,t)=>n+this.hands[s][t],0); }

  dirs(t, s) {
    const f = s === 0 ? -1 : 1;
    if (t === 1) return [[0, f]];
    if (t === 6) return [[-1, 2*f], [1, 2*f]];
    if (t === 7) return Array.from({length:this.rows-1},(_,k)=>[0, f*(k+1)]);
    if (t === 2 || t === 4 || t >= 8) return [[-1, f], [0, f], [1, f], [-1, 0], [1, 0], [0, -f]];
    if (t === 5) return [[-1, f], [0, f], [1, f], [-1, -f], [1, -f]];
    if (t === 3) return [[-1, -1], [0, -1], [1, -1], [-1, 0], [1, 0], [-1, 1], [0, 1], [1, 1]];
    return [];
  }

  validStep(t, s, i, j) {
    if (!this.inBoard(i) || !this.inBoard(j)) return false;
    const dx = j % 5 - i % 5, dy = this.row(j) - this.row(i);
    if (t === 7) {
      const f = s === 0 ? -1 : 1;
      if (dx !== 0 || dy*f <= 0) return false;
      for (let k=i+5*f; k!==j; k+=5*f) if (this.b[k] !== null) return false;
      return true;
    }
    return this.dirs(t, s).some(d => d[0] === dx && d[1] === dy);
  }

  static shuffle(values) {
    const a = values.slice();
    for (let i = a.length - 1; i > 0; i--) {
      const j = Math.floor(Math.random() * (i + 1));
      [a[i], a[j]] = [a[j], a[i]];
    }
    return a;
  }

  remaining(t) {
    return this.stock.filter(x => x === t).length - Object.values(this.pieces).filter(p => p.s === 0 && p.t === t).length;
  }

  _place(i, t, s) {
    const id = 'p' + this.nextId++;
    this.pieces[id] = { s, t };
    this.b[i] = id;
    return id;
  }

  placeSetup(i, t) {
    if (this.phase !== 'setup' || !this.inBoard(i) || i < this.N - 10 || this.b[i] !== null || !this.stock.includes(t) || this.remaining(t) <= 0) return false;
    this._place(i, t, 0);
    return true;
  }

  removeSetup(i) {
    if (this.phase !== 'setup' || !this.inBoard(i) || this.b[i] === null || this.pieces[this.b[i]].s !== 0) return false;
    delete this.pieces[this.b[i]];
    this.b[i] = null;
    return true;
  }

  clearSetup() {
    if (this.phase !== 'setup') return false;
    this.b.fill(null);
    this.pieces = {};
    this.nextId = 0;
    return true;
  }

  randomSetup() {
    // Guard here as well as in clearSetup: a stale UI callback must not alter a game.
    if (this.phase !== 'setup') return false;
    this.clearSetup();
    const cells = FuseGame.shuffle(Array.from({ length: 10 }, (_, i) => this.N - 10 + i));
    this.stock.forEach((t, i) => this._place(cells[i], t, 0));
    return true;
  }

  initBeliefs(s) {
    const ids = this.b.filter(id => id !== null && this.pieces[id].s === s), out = [], stride=this.handStride, types=[...new Set(this.stock)].sort((a,b)=>a-b);
    function rec(k, remaining, p) {
      if (k === ids.length) { out.push({ p: { ...p }, h: Array(stride).fill(0), w: 1 }); return; }
      for (const t of types) if (remaining[t]) {
        remaining[t]--;
        p[ids[k]] = t;
        rec(k + 1, remaining, p);
        remaining[t]++;
      }
    }
    const remaining=Array(stride).fill(0); for(const t of this.stock) remaining[t]++;
    rec(0, remaining, {});
    return this.normalize(out);
  }

  aiSetup() {
    // Every king square receives the same number of candidate formations. The
    // score uses only the AI's prospective army, never human concealed types.
    // A smoothed draw from candidates retains variety instead of always using
    // a recognizable central-king template.
    const candidates = [];
    for (let king = 0; king < 10; king++) for (let sample = 0; sample < 8; sample++) {
      const cells = [king, ...FuseGame.shuffle(Array.from({ length: 10 }, (_, i) => i).filter(i => i !== king))].slice(0, this.stock.length);
      const own = Array(this.N).fill(0);
      cells.forEach((square, k) => { own[square] = this.stock[k]; });
      const coverage = Array(this.N).fill(0);
      let score = 0, kingMoves = 0, guards = 0, forwardOptions = 0;
      for (let k = 0; k < cells.length; k++) {
        const square = cells[k], t = this.stock[k];
        let mobility = 0, protectsKing = false;
        for (const [dx, dy] of this.dirs(t, 1)) {
          const x = square % 5 + dx, y = this.row(square) + dy;
          if (x < 0 || x >= 5 || y < 0 || y >= this.rows) continue;
          const to = y * 5 + x;
          coverage[to]++;
          if (!own[to]) { mobility++; if (dy > 0) forwardOptions++; }
          if (to === king && t !== 3) protectsKing = true;
          if (t === 7 && own[to]) break;
        }
        if (t === 1) {
          score += own[square + 5] ? -1.6 : 2.2;
          if (square >= 5) score += 0.7;
        } else if (t === 3) kingMoves = mobility;
        else {
          score += mobility * 0.45;
          if (square >= 5) score += 0.4;
        }
        if (protectsKing) guards++;
      }
      score += Math.min(3, guards) * 2.4 + Math.min(4, kingMoves) * 0.55;
      score += Math.min(8, forwardOptions) * 0.25;
      // Several mutually supported pieces are preferable to a single exposed
      // bodyguard; the king's own coverage alone is not counted as a shield.
      for (const square of cells) if (square !== king && coverage[square] >= 2) score += 0.4;
      if (!guards) score -= 1.5;
      candidates.push({ cells, score });
    }
    const best = Math.max(...candidates.map(c => c.score));
    const temperature = this.level === 3 ? 2.8 : 4;
    const weights = candidates.map(c => Math.exp((c.score - best) / temperature));
    const total = weights.reduce((sum, w) => sum + w, 0);
    let choice = Math.random();
    for (let i = 0; i < candidates.length; i++) {
      choice -= 0.1 / candidates.length + 0.9 * weights[i] / total;
      if (choice <= 0 || i === candidates.length - 1) return candidates[i].cells;
    }
    return candidates[0].cells;
  }

  start(first = this.first) {
    if (this.phase !== 'setup' || Object.keys(this.pieces).length !== this.stock.length || this.stock.some(t => this.remaining(t) !== 0)) return false;
    first = first === 'r' ? 'r' : Number(first);
    if (![0, 1, 'r'].includes(first)) return false;
    this.first = first;
    let cells = FuseGame.shuffle(Array.from({ length: 10 }, (_, i) => i));
    let lineup = FuseGame.shuffle(this.stock);
    if (this.level > 1) {
      cells = this.aiSetup();
      lineup = this.stock;
    }
    lineup.forEach((t, i) => this._place(cells[i], t, 1));
    this.beliefs = [this.initBeliefs(0), this.initBeliefs(1)];
    this.turn = first === 'r' ? Math.floor(Math.random() * 2) : first;
    this.phase = 'play';
    this.record();
    if (!this.moves(this.turn).length) this.finish(1 - this.turn, '相手に合法手なし');
    return true;
  }

  moves(s = this.turn) {
    if (s !== 0 && s !== 1) return [];
    const out = [];
    for (let i = 0; i < this.N; i++) {
      const id = this.b[i];
      if (id === null || this.pieces[id].s !== s) continue;
      for (const [dx, dy] of this.dirs(this.pieces[id].t, s)) {
        const x = i % 5 + dx, y = this.row(i) + dy;
        if (x < 0 || x >= 5 || y < 0 || y >= this.rows) continue;
        const j = y * 5 + x;
        if (!this.validStep(this.pieces[id].t, s, i, j)) continue;
        if (this.b[j] === null || this.pieces[this.b[j]].s !== s) {
          out.push([i,j]);
          if(this.canPromote(this.pieces[id].t,s,i,j))out.push([i,j,1]);
        }
      }
    }
    if (this.reuse) for (const t of this.dropTypes) if (this.hands[s][t]) {
      for (let j = 0; j < this.N; j++) if (this.b[j] === null && this.dropZone(s, t, j)) out.push([this.N - 1 + t, j]);
    }
    return out;
  }

  publicKey(board = this.b, who = this.turn, pend = this.pending, hands = [this.totalHand(0), this.totalHand(1)]) {
    return JSON.stringify([board.map(id => id === null ? '' : this.pieces[id].s), who, pend, hands]);
  }

  record() {
    const publicKey = this.publicKey();
    this.publicCounts.set(publicKey, (this.publicCounts.get(publicKey) || 0) + 1);
    const key = JSON.stringify([this.b.map(id => id === null ? 0 : (this.pieces[id].s ? 1 : -1) * this.pieces[id].t), this.hands, this.turn, this.pending]);
    const count = (this.counts.get(key) || 0) + 1;
    this.counts.set(key, count);
    return count;
  }

  finish(s, message) {
    this.phase = 'end';
    this.winner = s;
    this.result = (s === null ? '引き分け' : s === 0 ? 'あなたの勝ち！' : 'AIの勝ち') + ' — ' + message;
  }

  normalize(hypotheses) {
    if (!hypotheses.length) return hypotheses;
    let total = 0;
    for (const h of hypotheses) {
      // A tiny positive floor keeps logically possible states in support.
      h.w = Number.isFinite(h.w) && h.w > 0 ? Math.max(1e-300, h.w) : 1e-300;
      total += h.w;
    }
    for (const h of hypotheses) h.w /= total;
    return hypotheses;
  }

  merge(hypotheses) {
    if (!hypotheses.length) return hypotheses;
    const merged = new Map();
    const ids = Object.keys(hypotheses[0].p).sort();
    for (const h of hypotheses) {
      const key = ids.map(id => h.p[id].toString(36)).join('') + '/' + h.h.join(',');
      const previous = merged.get(key);
      if (previous) previous.w += h.w;
      else merged.set(key, h);
    }
    return this.normalize(Array.from(merged.values()));
  }

  possible(s, id) {
    return Array.from(new Set(this.beliefs[s].map(h => h.p[id]).filter(Boolean)));
  }

  marginal(s) {
    const probs = {}, attacks = new Float64Array(this.N);
    for (const h of this.beliefs[s]) {
      const attacked = new Uint8Array(this.N);
      for (let i = 0; i < this.N; i++) {
        const id = this.b[i], t = h.p[id];
        if (!t) continue;
        const probabilities = probs[id] || (probs[id] = Array(this.handStride).fill(0));
        probabilities[t] += h.w;
        for (const [dx, dy] of this.dirs(t, s)) {
          const x = i % 5 + dx, y = this.row(i) + dy;
          if (x >= 0 && x < 5 && y >= 0 && y < this.rows && this.validStep(t,s,i,y*5+x)) attacked[y * 5 + x] = 1;
        }
      }
      for (let i = 0; i < this.N; i++) attacks[i] += attacked[i] * h.w;
    }
    return { probs, attacks };
  }

  // Soft action likelihood reads public enemy marginals, not actual enemy types.
  actionLikelihood(s, h, observed, enemy) {
    if (this.level !== 3) return 1;
    const [i, j] = observed, values = [0, 1, 3.2, 13, 3.2, 3, 2.4, 2.1, 3.2, 3.2, 3.2], options = [];
    const ownKing = this.b.findIndex(id => h.p[id] === 3);
    const preference = (t, from, to) => {
      const probabilities = enemy.probs[this.b[to]];
      let utility = 0;
      if (probabilities) for (let k = 1; k < this.handStride; k++) utility += probabilities[k] * values[k] * 0.9;
      const king = t === 3 ? to : ownKing;
      let risk = enemy.attacks[king] || 0;
      if (probabilities) risk *= 1 - 0.45 * (probabilities[3] || 0);
      utility -= 8 * risk;
      if (t !== 3) utility -= values[t] * 0.55 * (enemy.attacks[to] || 0);
      if (this.goal && t === 3) {
        utility += (s ? this.row(to) - this.row(from) : this.row(from) - this.row(to)) * 0.65;
        if (this.goalSquare(s, to)) utility += 5 * (1 - risk);
      }
      if (t === 1 && this.promotion && this.zone(s, to)) utility += 1.6;
      return utility;
    };
    for (let k = 0; k < this.N; k++) {
      const t = h.p[this.b[k]];
      if (!t) continue;
      for (const [dx, dy] of this.dirs(t, s)) {
        const x = k % 5 + dx, y = this.row(k) + dy;
        if (x < 0 || x >= 5 || y < 0 || y >= this.rows) continue;
        const z = y * 5 + x;
        if (this.b[z] !== null && this.pieces[this.b[z]].s === s || !this.validStep(t,s,k,z)) continue;
        options.push([k, z, preference(t, k, z)]);
      }
    }
    if (this.reuse) for (const t of this.dropTypes) if (h.h[t]) {
      for (let z = 0; z < this.N; z++) if (this.b[z] === null && this.dropZone(s, t, z)) {
        options.push([this.N - 1 + t, z, -0.4 + (t === 1 ? 0.1 : 0.5) - 0.2 * (enemy.attacks[z] || 0)]);
      }
    }
    if (!options.length) return 1;
    let best = -Infinity;
    for (const move of options) best = Math.max(best, move[2]);
    let sum = 0, probability = 0;
    for (const move of options) {
      const p = Math.exp(0.65 * (move[2] - best));
      sum += p;
      if (move[0] === i && move[1] === j) probability += p;
    }
    return probability ? Math.pow(0.45 + 0.55 * probability / sum * options.length, 0.55) : 1;
  }

  updateBeliefs(s, i, j, id, capturedId, capturedType, reached) {
    const out = [], isDrop = i >= this.N;
    // Only the optional policy weighting is bounded. Every logically possible
    // type assignment survives, including very unlikely ones and drop branches.
    const useLikelihood = this.level === 3 && this.beliefs[0].length <= 2048 && this.beliefs[1].length <= 2048;
    const enemy = useLikelihood ? this.marginal(1 - s) : null;
    for (const h of this.beliefs[s]) {
      if (isDrop) {
        const candidates = this.dropTypes.filter(t => h.h[t] > 0 && this.dropZone(s, t, j));
        for (const t of candidates) {
          const next = { p: { ...h.p, [id]: t }, h: h.h.slice(), w: h.w / candidates.length };
          next.h[t]--;
          if (enemy) next.w *= this.actionLikelihood(s, h, [this.N - 1 + t, j], enemy);
          out.push(next);
        }
      } else {
        const t = h.p[id];
        if (!t || !this.validStep(t, s, i, j)) continue;
        if (this.goal && (t === 3 && this.goalSquare(s, j)) !== reached) continue;
        // Promotion is concealed. A legal optional promotion creates both
        // possible observed states, independent of the actual private choice.
        const types=this.canPromote(t,s,i,j)?[t,this.promotionType(t)]:[this.promote(t,s,j,i)];
        const weight=h.w*(enemy?this.actionLikelihood(s,h,[i,j],enemy):1)/types.length;
        for(const nt of types){
          const next={p:{...h.p,[id]:nt},h:h.h.slice(),w:weight};
          if(this.reuse&&capturedType&&capturedType!==3)next.h[this.base(capturedType)]++;
          out.push(next);
        }
      }
    }
    const moving = this.merge(out);
    const defending = capturedId === null ? this.beliefs[1 - s] : this.merge(this.beliefs[1 - s]
      .filter(h => h.p[capturedId] === capturedType)
      .map(h => {
        const p = { ...h.p };
        delete p[capturedId];
        return { p, h: h.h.slice(), w: h.w };
      }));
    if (!moving.length || !defending.length) throw new Error('推理状態の整合性を確認できませんでした。');
    this.beliefs[s] = moving;
    this.beliefs[1 - s] = defending;
  }

  // After a move OR a drop, only the moving side learns the identities of
  // surviving adjacent enemies. beliefs[t] already represents the other
  // side's knowledge of side t. Filtering that set preserves deductions
  // and memories as pieces move, promote, are captured, or are re-dropped.
  scoutNeighbors(s, j) {
    if (!this.scout) return [];
    const enemy = 1 - s, seen = [], newlyKnown = [];
    for (const [dx, dy] of this.dirs(3, s)) {
      const x = j % 5 + dx, y = this.row(j) + dy;
      if (x < 0 || x >= 5 || y < 0 || y >= this.rows) continue;
      const square = y * 5 + x, id = this.b[square];
      if (id === null || this.pieces[id].s !== enemy) continue;
      const t = this.pieces[id].t;
      seen.push({ id, t });
      if (this.possible(enemy, id).length > 1) newlyKnown.push({ square, t });
    }
    if (seen.length) {
      const matching = this.beliefs[enemy].filter(h => seen.every(p => h.p[p.id] === p.t));
      if (!matching.length) throw new Error('偵察情報と推理状態が一致しません。');
      this.beliefs[enemy] = this.normalize(matching);
    }
    return newlyKnown;
  }

  play(move) {
    if (this.phase !== 'play' || !Array.isArray(move) || (move.length !== 2 && (move.length !== 3 || move[2] !== 1))) return false;
    const [i, j] = move, s = this.turn;
    if (!this.moves(s).some(m => m[0] === i && m[1] === j && (m[2]||0)===(move[2]||0))) return false;
    const drop = i >= this.N;
    const id = drop ? 'p' + this.nextId : this.b[i];
    const t = drop ? i - this.N + 1 : this.pieces[id].t;
    const capturedId = this.b[j];
    const capturedType = capturedId === null ? 0 : this.pieces[capturedId].t;
    const oldPending = this.pending;
    const reached = this.goal && t === 3 && this.goalSquare(s, j);
    this.updateBeliefs(s, i, j, id, capturedId, capturedType, reached);
    if (drop) {
      this.nextId++;
      this.hands[s][t]--;
      this.pieces[id] = { s, t };
      this.last = [j];
    } else {
      this.b[i] = null;
      this.pieces[id].t = this.promote(t,s,j,i,move[2]===1);
      this.last = [i, j];
    }
    this.b[j] = id;
    const names = ['', '歩', '金', '王', 'と', '銀', '桂', '香', '成銀', '成桂', '成香'];
    let note = '';
    if (capturedId !== null) {
      this.caps[s].push(names[capturedType]);
      if (this.reuse && capturedType !== 3) this.hands[s][this.base(capturedType)]++;
      delete this.pieces[capturedId];
      note = ' × ' + names[capturedType];
    }
    if (reached) note += ' 王到達';
    const discovered = this.scoutNeighbors(s, j);
    if (discovered.length) note += ' ／偵察：' + discovered.map(p => this.coord(p.square) + names[p.t]).join('・');
    this.history.push((s === 0 ? '▲' : '▽') + ' ' + (drop ? '駒打ち ' + this.coord(j) : this.coord(i) + ' → ' + this.coord(j)) + note);
    // Capturing either king ends the game before a pending try can resolve.
    if (capturedType === 3) { this.finish(s, '王を捕獲'); return true; }
    if (oldPending !== null) { this.finish(oldPending, '敵陣到達'); return true; }
    this.pending = reached ? s : null;
    this.turn = 1 - s;
    if (!this.moves(this.turn).length) { this.finish(s, '相手に合法手なし'); return true; }
    if (this.record() >= 4) { this.finish(null, '同一局面が4回'); return true; }
    if (this.history.length >= 100) { this.finish(null, '100手に到達'); return true; }
    return true;
  }

  // The notification reveals only a binary fact about the receiving side's
  // own king. Occupancy is public; the attacker types remain concealed.
  kingThreats(s) {
    const king=this.b.findIndex(id=>id!==null&&this.pieces[id].s===s&&this.pieces[id].t===3);
    if(king<0)return [];
    const threats=[];
    for(let i=0;i<this.N;i++){
      const id=this.b[i];
      if(id===null||this.pieces[id].s===s)continue;
      let mask=0;
      for(let t=1;t<this.handStride;t++)if(this.validStep(t,1-s,i,king))mask|=1<<t;
      if(mask)threats.push({id,mask});
    }
    return threats;
  }

  isInCheck(s) {
    return this.kingThreats(s).some(({id,mask})=>!!(mask&(1<<this.pieces[id].t)));
  }

  makeExpertInput({checkNotice=false}={}) {
    let hypotheses = this.beliefs[0];
    // Only condition the AI's current search on its own private check
    // notification; never send the human king's notification to the AI.
    // Public beliefs stay intact (past private notifications are not replayed).
    const observeCheck=checkNotice&&this.phase==='play'&&this.turn===1;
    if(observeCheck){
      const threats=this.kingThreats(1);
      const checked=threats.some(({id,mask})=>!!(mask&(1<<this.pieces[id].t)));
      hypotheses=hypotheses.filter(h=>threats.some(({id,mask})=>!!(mask&(1<<h.p[id])))===checked);
    }
    if (!hypotheses.length) return null;
    // Search worlds use the actual AI-owned pieces and hypothetical human
    // pieces; the only new observation is the binary private check signal.
    const worlds = hypotheses.map(h => ({
      a: this.b.map(id => id === null ? 0 : this.pieces[id].s === 1 ? this.pieces[id].t : -h.p[id]),
      h: [...h.h, ...this.hands[1]]
    }));
    const mass=observeCheck?(hypotheses.reduce((sum,h)=>sum+h.w,0)||1):1;
    const weights = hypotheses.map(h => this.level === 3 ? 0.15 / hypotheses.length + 0.85 * h.w/mass : 1 / hypotheses.length);
    const publicAI = this.beliefs[1].map(h => ({ a: this.b.map(id => h.p[id] || 0), h: h.h.slice(), w: h.w }));
    const publicVisits = {};
    for (const [i, j] of this.moves(1)) {
      const next = this.b.slice(), counts = [this.totalHand(0), this.totalHand(1)];
      if (i >= this.N) { next[j] = 'NEW'; counts[1]--; }
      else {
        if (this.reuse && next[j] !== null && this.pieces[next[j]].s === 0) counts[1]++;
        next[j] = next[i];
        next[i] = null;
      }
      const reached = this.goal && i < this.N && this.pieces[this.b[i]].t === 3 && this.goalSquare(1, j);
      const key = JSON.stringify([next.map(id => id === null ? '' : id === 'NEW' ? 1 : this.pieces[id].s), 0, reached ? 1 : null, counts]);
      publicVisits[i * this.N + j] = this.publicCounts.get(key) || 0;
    }
    return { rows: this.rows, pawnCount: this.pawnCount, pieceSet: this.pieceSet, handStride: this.handStride, worlds, weights, publicAI, goal: this.goal, promotion: this.promotion, reuse: this.reuse, scout: this.scout, pending: this.pending !== null, level: this.level, publicVisits, checkNotice:!!checkNotice };
  }

  packBeliefs() {
    return this.beliefs.map((hs,s)=>{
      const ids=this.b.filter(id=>id!==null&&this.pieces[id].s===s);
      const states=hs.map(h=>ids.map(id=>h.p[id].toString(36)).join('')+h.h.map(n=>n.toString(36)).join('')).join('');
      const uniform=hs.every(h=>h.w===hs[0]?.w);
      return {states,weights:uniform?null:hs.map(h=>h.w)};
    });
  }
  toJSON(compact = false) {
    return {
      version: 11, rows: this.rows, pawnCount: this.pawnCount, pieceSet: this.pieceSet, level: this.level, first: this.first,
      goal: this.goal, promotion: this.promotion, reuse: this.reuse, scout: this.scout,
      b: this.b.slice(), pieces: Object.fromEntries(Object.entries(this.pieces).map(([id, p]) => [id, { ...p }])),
      phase: this.phase, turn: this.turn, history: this.history.slice(), caps: this.caps.map(a => a.slice()),
      pending: this.pending, result: this.result, winner: this.winner, last: this.last.slice(),
      counts: Array.from(this.counts), publicCounts: Array.from(this.publicCounts),
      hands: this.hands.map(h => h.slice()),
      beliefEncoding: compact===true?'packed-v1':undefined,
      beliefs: compact===true?this.packBeliefs():this.beliefs.map(hs => hs.map(h => ({ p: { ...h.p }, h: h.h.slice(), w: h.w }))),
      nextId: this.nextId
    };
  }

  static fromJSON(source) {
    const invalid = () => { throw new Error('保存された対局データを読み込めませんでした。'); };
    const object = value => value !== null && typeof value === 'object' && !Array.isArray(value);
    const integer = (value, min, max) => Number.isInteger(value) && value >= min && value <= max;
    let data;
    try { data = typeof source === 'string' ? JSON.parse(source) : source; } catch (_) { return invalid(); }
    if (!object(data) || ![7, 8, 9, 10, 11].includes(data.version) || ![5, 6].includes(data.rows) || !integer(data.pawnCount, 2, 5) || ![1, 2, 3].includes(data.level) || ![0, 1, 'r'].includes(data.first)) return invalid();
    if (['goal', 'promotion', 'reuse'].some(key => typeof data[key] !== 'boolean')) return invalid();

    if (data.version === 7) {
      // Continue an existing game under its original two-gold rules. Changing a
      // live gold into a silver would invalidate its moves and public inferences.
      // A new game, constructed without pieceSet, uses the new silver stock.
      try {
        data = JSON.parse(JSON.stringify(data));
        const expandHand = h => {
          if (!Array.isArray(h) || h.length !== 3) return invalid();
          return [h[0], h[1], h[2], 0, 0, 0];
        };
        if (!Array.isArray(data.hands) || data.hands.length !== 2 || !Array.isArray(data.beliefs) || data.beliefs.length !== 2 || !Array.isArray(data.counts)) return invalid();
        data.hands = data.hands.map(expandHand);
        data.beliefs = data.beliefs.map(hs => {
          if (!Array.isArray(hs)) return invalid();
          return hs.map(h => {
            if (!object(h)) return invalid();
            return { ...h, h: expandHand(h.h) };
          });
        });
        // Repetition keys also contain the old three-slot hands. Translate the
        // keys rather than losing previous occurrences when resuming the game.
        data.counts = data.counts.map(entry => {
          if (!Array.isArray(entry) || entry.length !== 2 || typeof entry[0] !== 'string') return invalid();
          const state = JSON.parse(entry[0]);
          if (!Array.isArray(state) || state.length !== 4 || !Array.isArray(state[1]) || state[1].length !== 2) return invalid();
          state[1] = state[1].map(expandHand);
          return [JSON.stringify(state), entry[1]];
        });
        data.version = 8;
        data.pieceSet = 'double-gold';
      } catch (_) { return invalid(); }
    }
    // An old game cannot retroactively apply reconnaissance to past turns.
    if (data.version === 8) data = { ...data, version: 9, scout: false };
    if (typeof data.scout !== 'boolean') return invalid();
    if (!['gold-silver', 'double-gold', 'range', 'range-promote'].includes(data.pieceSet)) return invalid();
    const game = new FuseGame(data);
    const goldPerSide = game.pieceSet === 'double-gold' ? 2 : 1;
    const silverPerSide = game.pieceSet === 'double-gold' ? 0 : 1;
    const initial = Array(game.handStride).fill(0);for(const t of game.stock)initial[t]++;
    const droppable = game.dropTypes;
    const handTotal = h => droppable.reduce((n,t)=>n+h[t],0);
    if (!['setup', 'play', 'end'].includes(data.phase) || ![0, 1].includes(data.turn) || ![null, 0, 1].includes(data.pending) || ![null, 0, 1].includes(data.winner)) return invalid();
    if (!Array.isArray(data.b) || data.b.length !== game.N || !object(data.pieces) || !integer(data.nextId, 0, 10000)) return invalid();
    const ids = data.b.filter(id => id !== null), pieceIds = Object.keys(data.pieces);
    if (ids.length > 2 * game.stock.length || new Set(ids).size !== ids.length || ids.length !== pieceIds.length) return invalid();
    if (ids.some(id => typeof id !== 'string' || !/^p\d+$/.test(id) || !Object.prototype.hasOwnProperty.call(data.pieces, id) || Number(id.slice(1)) >= data.nextId)) return invalid();
    const sideIds = [[], []], material = [Array(game.handStride).fill(0), Array(game.handStride).fill(0)];
    for (const id of ids) {
      const p = data.pieces[id];
      if (!object(p) || ![0, 1].includes(p.s) || !integer(p.t, 1, game.handStride-1) || !initial[game.base(p.t)]) return invalid();
      sideIds[p.s].push(id);
      material[p.s][game.base(p.t)]++;
    }
    const validHand = h => Array.isArray(h) && h.length === game.handStride && h.every((n,t)=>droppable.includes(t)?integer(n,0,2*initial[t]):n===0);
    if (!Array.isArray(data.hands) || data.hands.length !== 2 || data.hands.some(h => !validHand(h))) return invalid();
    if (!data.reuse && data.hands.some(h => handTotal(h))) return invalid();
    for (let s = 0; s < 2; s++) {
      for (const t of droppable) material[s][t] += data.hands[s][t];
      if (material[s][3] > 1) return invalid();
    }
    if (droppable.some(t => material[0][t] + material[1][t] > 2 * initial[t])) return invalid();
    if (data.phase === 'setup') {
      if (sideIds[1].length || data.hands.some(h => handTotal(h)) || data.pending !== null || data.winner !== null) return invalid();
      if (droppable.some(t => material[0][t] > initial[t]) || ids.some(id => game.base(data.pieces[id].t)!==data.pieces[id].t)) return invalid();
      if (data.b.some((id, i) => id !== null && i < game.N - 10)) return invalid();
    } else {
      if (data.reuse && droppable.some(t => material[0][t] + material[1][t] !== 2 * initial[t])) return invalid();
      if (data.phase === 'play' && (material[0][3] !== 1 || material[1][3] !== 1 || data.winner !== null)) return invalid();
      if (material[0][3] + material[1][3] < 1) return invalid();
    }
    if (!data.goal && data.pending !== null) return invalid();
    if (data.pending !== null && data.phase === 'play') {
      const kingSquare = data.b.findIndex(id => id !== null && data.pieces[id].s === data.pending && data.pieces[id].t === 3);
      if (data.pending !== 1 - data.turn || !game.goalSquare(data.pending, kingSquare)) return invalid();
    }
    if (!Array.isArray(data.history) || data.history.length > 100 || data.history.some(s => typeof s !== 'string' || s.length > 160)) return invalid();
    const capturedNames = ['歩','金','王','と',...(silverPerSide?['銀']:[]),...(game.handStride>=8?['桂','香']:[]),...(game.optionalPromotion?['成銀','成桂','成香']:[])];
    if (!Array.isArray(data.caps) || data.caps.length !== 2 || data.caps.some(a => !Array.isArray(a) || a.length > 100 || a.some(t => !capturedNames.includes(t)))) return invalid();
    if (typeof data.result !== 'string' || data.result.length > 200 || !Array.isArray(data.last) || data.last.length > 2 || data.last.some(i => !game.inBoard(i))) return invalid();
    const validCounts = a => Array.isArray(a) && a.length <= 102 && a.every(e => Array.isArray(e) && e.length === 2 && typeof e[0] === 'string' && e[0].length <= 1200 && integer(e[1], 1, 101));
    if (!validCounts(data.counts) || !validCounts(data.publicCounts)) return invalid();
    if (!Array.isArray(data.beliefs) || data.beliefs.length !== 2) return invalid();
    if(data.beliefEncoding==='packed-v1'){
      try{
        const beliefs=data.beliefs.map((pack,s)=>{
          const size=sideIds[s].length+game.handStride;
          if(!object(pack)||typeof pack.states!=='string'||pack.states.length%size!==0)return invalid();
          const n=pack.states.length/size;
          if(n>300000||pack.weights!==null&&(!Array.isArray(pack.weights)||pack.weights.length!==n))return invalid();
          const hs=[];
          for(let k=0;k<n;k++){
            const part=pack.states.slice(k*size,(k+1)*size),p={};
            sideIds[s].forEach((id,j)=>{p[id]=parseInt(part[j],36);});
            const h=Array.from(part.slice(sideIds[s].length),c=>parseInt(c,36));
            hs.push({p,h,w:pack.weights===null?1/n:pack.weights[k]});
          }
          return hs;
        });
        data={...data,beliefs};
      }catch(_){return invalid();}
    }else if(data.beliefEncoding!==undefined)return invalid();
    for (let s = 0; s < 2; s++) {
      const hs = data.beliefs[s];
      if (!Array.isArray(hs) || hs.length > 300000 || (data.phase === 'setup' ? hs.length !== 0 : hs.length === 0)) return invalid();
      let sum = 0, trueState = false;
      for (const h of hs) {
        if (!object(h) || !object(h.p) || Object.keys(h.p).length !== sideIds[s].length || !validHand(h.h) || !Number.isFinite(h.w) || h.w < 0 || h.w > 1.000001) return invalid();
        const counts = h.h.slice();
        let actual = droppable.every(t => h.h[t] === data.hands[s][t]);
        for (const id of sideIds[s]) {
          const t = h.p[id];
          if (!integer(t, 1, game.handStride-1) || !initial[game.base(t)]) return invalid();
          counts[game.base(t)]++;
          actual = actual && t === data.pieces[id].t;
        }
        if (counts.some((n, t) => n !== material[s][t]) || handTotal(h.h) !== handTotal(data.hands[s])) return invalid();
        trueState = trueState || actual;
        sum += h.w;
      }
      if (data.phase !== 'setup' && (!trueState || Math.abs(sum - 1) > 0.00001)) return invalid();
    }
    // Clone accepted data so later caller mutation cannot change a live game.
    const accepted = JSON.parse(JSON.stringify(data));
    for (const key of ['b', 'pieces', 'phase', 'turn', 'history', 'caps', 'pending', 'result', 'winner', 'last', 'hands', 'beliefs', 'nextId']) game[key] = accepted[key];
    game.counts = new Map(accepted.counts);
    game.publicCounts = new Map(accepted.publicCounts);
    return game;
  }
}

if (typeof module !== 'undefined' && module.exports) module.exports = { FuseGame };
