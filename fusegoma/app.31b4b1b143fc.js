/* 伏駒将棋 Ver.12 — browser UI; rules and concealed information live in FuseGame. */
(function () {
  'use strict';
  const $ = id => document.getElementById(id);
  const names = ['', '歩', '金', '王', 'と', '銀', '桂', '香', '成銀', '成桂', '成香'];
  const storageKey = 'fusegoma-v11-game';
  const previousStorageKeys = ['fusegoma-v10-game', 'fusegoma-v9-game', 'fusegoma-v8-game', 'fusegoma-v7-game'];
  const placementTypes = () => [3, 2, 5, 6, 7, 1].filter(t => game.stock.includes(t));
  const handTypes = () => [2, 5, 6, 7, 1].filter(t => game.stock.includes(t));
  const handDescription = h => handTypes().map(t => names[t] + (h[t] || 0)).join(' ');
  const settingIds = ['rows', 'pawnCount', 'level', 'first', 'reuse', 'promotion', 'try', 'scout'];
  let game, selected = null, choice = 3, showEnd = false, promotionMove = null;
  let worker = null, blobURL = null, timer = null, watchdog = null, epoch = 0;
  let aiBusy = false, aiMessage = '', storageAvailable = true, saved = false;

  function readOptions() {
    return { rows: Number($('rows').value), pawnCount: Number($('pawnCount').value),
      level: Number($('level').value), first: $('first').value === 'r' ? 'r' : Number($('first').value),
      reuse: $('reuse').checked, promotion: $('promotion').checked, goal: $('try').checked, scout: $('scout').checked };
  }
  function syncSettings() {
    $('rows').value = String(game.rows); $('pawnCount').value = String(game.pawnCount);
    $('level').value = String(game.level); $('first').value = String(game.first);
    $('reuse').checked = game.reuse; $('promotion').checked = game.promotion; $('try').checked = game.goal; $('scout').checked = game.scout;
  }
  function notice(text) {
    $('saveNotice').textContent = text; $('saveNotice').hidden = !text;
  }
  function saveGame() {
    if (!game) return;
    try {
      localStorage.setItem(storageKey, JSON.stringify({ version: 11, game: game.toJSON(true), choice, savedAt: Date.now() }));
      saved = true; storageAvailable = true;
    } catch (_) { storageAvailable = false; }
    $('autosaveStatus').textContent = storageAvailable ? (saved ? '保存済み' : '自動保存') : 'この表示では保存できません';
  }
  function stopWorker() {
    if (worker) { worker.terminate(); worker = null; }
    if (blobURL) { URL.revokeObjectURL(blobURL); blobURL = null; }
    if (watchdog) { clearTimeout(watchdog); watchdog = null; }
  }
  function cancelAI() {
    epoch++; stopWorker(); if (timer) clearTimeout(timer); timer = null; aiBusy = false;
  }
  function freshGame(message) {
    cancelAI(); const options=readOptions(); if(game?.handStride<8)options.scout=false; game = new FuseGame({...options,pieceSet:'range-promote'}); syncSettings(); selected = null; choice = 3; showEnd = false; aiMessage = '';
    $('retryAI').hidden = true; notice(message || ''); saveGame(); render();
  }
  function doMove(move) {
    if (!game.play(move)) return false;
    selected = null; notice(''); saveGame(); render();
    if (game.phase === 'play' && game.turn === 1) scheduleAI();
    return true;
  }
  function tap(i) {
    if (game.phase === 'setup') {
      if (i < game.N - 10) return;
      if (game.b[i] != null) { choice = game.pieces[game.b[i]].t; game.removeSetup(i); }
      else if (game.remaining(choice) > 0) {
        game.placeSetup(i, choice);
        if (!game.remaining(choice)) choice = placementTypes().find(t => game.remaining(t) > 0) || choice;
      }
      saveGame(); render(); return;
    }
    if (game.phase !== 'play' || game.turn !== 0 || aiBusy) return;
    const id = game.b[i];
    if (id != null && game.pieces[id].s === 0) { selected = selected === i ? null : i; render(); return; }
    if (selected !== null && game.moves(0).some(m => m[0] === selected && m[1] === i)) {
      const choices=game.moves(0).filter(m=>m[0]===selected&&m[1]===i);
      if(choices.length>1){
        const t=game.pieces[game.b[selected]].t;
        promotionMove=[selected,i];
        $('promotionQuestion').textContent=names[t]+'を'+names[game.promotionType(t)]+'にしますか？';
        $('promoteYes').textContent='成る（'+names[game.promotionType(t)]+'）';
        const dialog=$('promotionDialog');
        if(typeof dialog.showModal==='function')dialog.showModal();
        else { const yes=window.confirm($('promotionQuestion').textContent+'（OK：成る、キャンセル：成らない）');const m=promotionMove;promotionMove=null;doMove(yes?[...m,1]:m); }
      } else doMove(choices[0]);
    }
    else { selected = null; render(); }
  }
  function chooseHand(t) {
    const from = game.N - 1 + t;
    selected = selected === from ? null : from; render();
  }
  function scheduleAI() {
    if (game.phase !== 'play' || game.turn !== 1 || aiBusy) return;
    const currentEpoch = epoch;
    aiBusy = true; $('retryAI').hidden = true;
    aiMessage = game.level === 3 ? '複数の正体を想定して思考中…（目安11秒）' : 'AIが思考中…'; render();
    timer = setTimeout(function () {
      timer = null;
      if (currentEpoch !== epoch || game.phase !== 'play' || game.turn !== 1) return;
      let input;
      try { input = game.makeExpertInput({checkNotice:true}); } catch (err) { fail(err); return; }
      if (!input) { fail(new Error('No consistent hypotheses')); return; }
      let completed = false;
      function fail(err) {
        if (currentEpoch !== epoch) return;
        stopWorker(); aiBusy = false; aiMessage = 'AIの計算を完了できませんでした。「AIの思考を再開」を押してください。';
        $('retryAI').hidden = false; console.error('AI computation failed', err); render();
      }
      function done(answer, compatibility) {
        if (completed || currentEpoch !== epoch || game.phase !== 'play' || game.turn !== 1) return;
        const m = answer && answer.move;
        if (!m || !game.moves(1).some(x => x[0] === m[0] && x[1] === m[1] && (x[2]||0)===(m[2]||0))) { fail(new Error('Invalid AI move')); return; }
        completed = true; stopWorker(); aiBusy = false;
        const seconds = Number.isFinite(answer.elapsed) ? (answer.elapsed / 1000).toFixed(1) : '?';
        aiMessage = compatibility ? 'AI：互換モードで思考（計算時間を短縮）' : answer.reason === 'forced win'
          ? 'AI：現在の候補すべてで勝ちにつながる手を選択'
          : 'AI：探索 ' + (answer.depth || 0) + ' 手先 · ' + (answer.worlds || input.worlds.length) + ' 候補 · ' + seconds + ' 秒';
        doMove(m);
      }
      function compatibility() {
        if (completed || currentEpoch !== epoch) return;
        stopWorker();
        // Workers are normally available in Safari. Keep the UI responsive if the container disallows them.
        setTimeout(function () {
          if (completed || currentEpoch !== epoch) return;
          try { done(expertEngine(Object.assign({}, input, { budget: 450 })), true); }
          catch (err) { fail(err); }
        }, 30);
      }
      function attach(w, retryBlob) {
        worker = w;
        worker.onmessage = ev => {
          if (ev.data && !ev.data.error) done(ev.data, false);
          else compatibility();
        };
        worker.onerror = ev => {
          ev.preventDefault();
          if (currentEpoch !== epoch || completed) return;
          stopWorker(); if (retryBlob) launchBlob(); else compatibility();
        };
        watchdog = setTimeout(compatibility, 30000);
        worker.postMessage(input);
      }
      function launchBlob() {
        if (currentEpoch !== epoch || completed) return;
        stopWorker();
        try {
          const body = 'self.onmessage=function(e){try{self.postMessage((' + expertEngine.toString() + ')(e.data));}catch(err){self.postMessage({error:String(err)});}}';
          blobURL = URL.createObjectURL(new Blob([body], { type: 'text/javascript' }));
          attach(new Worker(blobURL), false);
        } catch (_) { compatibility(); }
      }
      try {
        if (document.documentElement.dataset.standalone !== 'true' && (location.protocol === 'https:' || location.protocol === 'http:')) attach(new Worker(new URL(document.documentElement.dataset.worker || 'ai-worker.js', location.href)), true);
        else launchBlob();
      } catch (_) { launchBlob(); }
    }, 70);
  }

  function render() {
    const setup = game.phase === 'setup', end = game.phase === 'end', humanTurn = game.phase === 'play' && game.turn === 0;
    const checked=humanTurn && game.isInCheck(0);
    const stockCount = game.stock.length, placed = Object.values(game.pieces).filter(p => p.s === 0).length;
    const legal = selected !== null && humanTurn ? game.moves(0).filter(m => m[0] === selected).map(m => m[1]) : [];
    const board = $('board'); board.className = 'board rows' + game.rows; board.textContent = '';
    board.setAttribute('aria-label', '将棋盤 縦' + game.rows + '段 横5列');
    for (let i = 0; i < game.N; i++) {
      const el = document.createElement('button'), id = game.b[i];
      el.type = 'button'; el.dataset.square = String(i);
      el.className = 'sq' + (i < 10 || i >= game.N - 10 ? ' home' : '') + (setup && i >= game.N - 10 ? ' setupCell' : '')
        + (selected === i ? ' sel' : '') + (legal.includes(i) ? ' legal' : '') + (game.last.includes(i) ? ' last' : '') + (id != null ? ' occupied' : '');
      let label = game.coord(i) + ' 空きマス';
      if (id != null) {
        const p = game.pieces[id], possibilities = setup ? [] : game.possible(p.s, id);
        const visible = p.s === 0 || (end && showEnd) || possibilities.length === 1;
        const shown = p.s === 0 || (end && showEnd) ? p.t : possibilities[0];
        const piece = document.createElement('span');
        piece.className = 'piece' + (p.s === 1 ? ' enemy' : '') + (visible && (shown===4||shown>=8) ? ' promoted' : '') + (visible&&shown>=8?' longName':'') + (!visible ? ' hiddenPiece' : '');
        piece.textContent = visible ? names[shown] : '？'; piece.setAttribute('aria-hidden', 'true'); el.appendChild(piece);
        label = game.coord(i) + ' ' + (p.s === 0 ? '自分の' : '相手の') + (visible ? names[shown] : '伏せ駒');
        if(checked && p.s===0 && p.t===3){el.classList.add('checkedKing');label+='（王手）';}
        if (!setup && p.s === 0 && possibilities.length === 1) {
          const mark = document.createElement('span'); mark.className = 'knownMark'; mark.setAttribute('aria-hidden', 'true'); el.appendChild(mark);
          label += '（相手に種類が確定）';
        }
      }
      if (legal.includes(i)) label += '、移動できます';
      el.setAttribute('aria-label', label);
      el.disabled = setup ? i < game.N - 10 : !humanTurn;
      el.addEventListener('click', () => tap(i)); board.appendChild(el);
    }
    $('setup').hidden = !setup;
    for (const id of settingIds) $(id).disabled = !setup;
    $('start').disabled = !setup || placed !== stockCount;
    $('start').textContent = placed === stockCount ? '対局開始' : 'あと' + (stockCount - placed) + '枚';
    $('reveal').hidden = !end; $('reveal').textContent = showEnd ? '伏せ駒に戻す' : '全駒を確認';
    $('boardSummary').textContent = '縦' + game.rows + ' × 横5 · 王1 ' + (game.pieceSet === 'double-gold' ? '金2' : '金1 銀1') + (game.handStride>=8?' 桂1 香1':'') + ' 歩' + game.pawnCount;
    $('turnCount').textContent = setup ? '配置中' : game.history.length + '手';
    $('status').className = 'status' + (aiBusy ? ' thinking' : '') + (end ? ' ended' : '') + (checked?' checkWarning':'');
    $('status').textContent = setup ? (placed === stockCount ? '配置できました。対局を始めましょう。' : '下2段に配置：あと' + (stockCount - placed) + '枚')
      : end ? game.result : (game.turn === 0 ? (checked?'王手！ 王を守ってください':'あなたの手番です') : 'AIが考えています') + (game.pending !== null ? ' ／ 王が最奥に到達！' : '');
    $('selectionHint').textContent = setup ? '下2段が配置エリアです' : selected !== null ? (selected >= game.N ? '印のある空きマスに打てます' : '印のあるマスに動けます') : end ? '終局' : '自分の駒をタップ';
    $('aiStats').textContent = aiMessage;
    // Both players know which of their own pieces were detected. Only actual
    // scouting observations (and deductions on the board) are displayed.
    const recentScout = game.history.slice(-2).filter(line => line.includes('／偵察：')).map(line =>
      (line.startsWith('▲') ? 'あなたが発見：' : 'AIに判明：') + line.split('／偵察：')[1]);
    $('scoutStatus').hidden = setup || !game.scout || !recentScout.length;
    $('scoutStatus').textContent = recentScout.join(' ／ ');
    $('settingsBadge').textContent = setup ? '次の一局をつくる' : '対局中は固定';
    $('settingsHint').textContent = setup ? (!game.optionalPromotion ? '旧ルールの配置です。「新しい対局」で成りを選べます。' : '王・金・銀・桂・香が各1枚。盤サイズや歩の枚数を変えると配置をやり直します。') : '変更する場合は「新しい対局」を押してください。';
    $('palette').classList.toggle('rangePalette', game.handStride>=8); $('palette').textContent = '';
    if (setup) for (const t of placementTypes()) {
      const button = document.createElement('button'); button.type = 'button'; button.className = choice === t ? 'chosen' : '';
      button.innerHTML = '<span class="pieceName">' + names[t] + '</span><span class="pieceCount">× ' + game.remaining(t) + '</span>';
      button.disabled = game.remaining(t) <= 0; button.setAttribute('aria-pressed', String(choice === t));
      button.setAttribute('aria-label', names[t] + ' 残り' + game.remaining(t) + '枚を配置');
      button.addEventListener('click', () => { choice = t; render(); }); $('palette').appendChild(button);
    }
    $('handPanel').hidden = setup || !game.reuse;
    $('handButtons').classList.toggle('rangeHand', game.handStride>=8); $('handButtons').textContent = '';
    if (!setup && game.reuse) for (const t of handTypes()) {
      const button = document.createElement('button'), from = game.N - 1 + t;
      button.type = 'button'; button.innerHTML = '<span class="pieceName">' + names[t] + '</span><span>× ' + game.hands[0][t] + '</span>';
      button.className = selected === from ? 'chosen' : '';
      button.disabled = !humanTurn || !game.hands[0][t] || !game.moves(0).some(m => m[0] === from);
      button.setAttribute('aria-pressed', String(selected === from)); button.setAttribute('aria-label', '持ち駒の' + names[t] + ' ' + game.hands[0][t] + '枚');
      button.addEventListener('click', () => chooseHand(t)); $('handButtons').appendChild(button);
    }
    let aiHandText = setup ? '王も伏せ駒' : game.reuse ? '持ち駒 ' + game.totalHand(1) + '枚' : '持ち駒なし';
    if (!setup && game.reuse) {
      const hs = game.beliefs[1];
      if (end && showEnd) aiHandText = '持ち駒：' + handDescription(game.hands[1]);
      else if (hs.length && hs.every(h => handTypes().every(t => h.h[t] === hs[0].h[t]))) aiHandText = '持ち駒：' + handDescription(hs[0].h);
    }
    $('aiHand').textContent = aiHandText;
    $('humanCaps').textContent = game.caps[0].join('・') || 'なし'; $('aiCaps').textContent = game.caps[1].join('・') || 'なし';
    $('logCount').textContent = game.history.length + '手'; $('log').textContent = '';
    game.history.forEach((line, i) => { const div = document.createElement('div'); div.textContent = (i + 1) + '. ' + line; $('log').appendChild(div); });
    if (!game.history.length) $('log').textContent = 'まだ対局していません';
    $('log').scrollTop = $('log').scrollHeight;
    $('promotionLabel').textContent=game.optionalPromotion?'成りを使う':'歩の成り';
    $('promotionHelp').textContent=game.optionalPromotion?'歩・銀・桂・香は敵陣2段で成り／不成を選択':'敵陣2段への歩の移動で自動成り';
    $('ruleSummary').textContent = '持ち駒 ' + (game.reuse ? 'ON' : 'OFF') + ' ／ '+(game.optionalPromotion?'成り':'歩成り')+' ' + (game.promotion ? 'ON' : 'OFF') + ' ／ 偵察 ' + (game.scout ? 'ON' : 'OFF');
    $('autosaveStatus').textContent = storageAvailable ? (saved ? '保存済み' : '自動保存') : 'この表示では保存できません';
  }

  function init() {
    game = new FuseGame({...readOptions(),pieceSet:'range-promote'});
    try {
      const raw = localStorage.getItem(storageKey) || previousStorageKeys.map(key => localStorage.getItem(key)).find(Boolean);
      if (raw) {
        const data = JSON.parse(raw);
        if ([7, 8, 9, 10, 11].includes(data.version) && data.game) {
          game = FuseGame.fromJSON(data.game); choice = [1, 2, 3, 5, 6, 7].includes(data.choice) ? data.choice : 3;

          if (game.phase === 'setup' && game.remaining(choice) <= 0) choice = placementTypes().find(t => game.remaining(t) > 0) || 3;
          saved = true; notice(!game.optionalPromotion ? '前回の対局は旧ルールのままです。「新しい対局」で歩・銀・桂・香の成りを選択できます。' : game.phase === 'play' ? '前回の対局を再開しました。' : '');
        }
      }
    } catch (err) {
      if (err && err.name === 'SecurityError') storageAvailable = false;
      else { game = new FuseGame({...readOptions(),pieceSet:'range-promote'}); notice('前回の保存を読み込めなかったため、新しい配置から始めます。'); }
    }
    syncSettings();
    $('randomSetup').addEventListener('click', () => { game.randomSetup(); selected = null; saveGame(); render(); });
    $('clearSetup').addEventListener('click', () => { game.clearSetup(); choice = 3; saveGame(); render(); });
    $('start').addEventListener('click', () => {
      if (!game.start(readOptions().first)) return;
      selected = null; notice(''); saveGame(); render(); if (game.turn === 1) scheduleAI();
    });
    $('newGame').addEventListener('click', () => {
      if (game.phase === 'play') {
        const dialog = $('newGameDialog');
        if (typeof dialog.showModal === 'function') dialog.showModal();
        else if (window.confirm('進行中の対局を終了し、配置からやり直しますか？')) freshGame();
      } else freshGame();
    });
    $('cancelNew').addEventListener('click', () => $('newGameDialog').close());
    $('confirmNew').addEventListener('click', () => { $('newGameDialog').close(); freshGame(); });
    for(const [id,promote] of [['promoteYes',true],['promoteNo',false]])$(id).addEventListener('click',()=>{
      const m=promotionMove;promotionMove=null;$('promotionDialog').close();
      if(m&&game.phase==='play'&&game.turn===0)doMove(promote?[...m,1]:m);
    });
    $('promoteCancel').addEventListener('click',()=>{promotionMove=null;$('promotionDialog').close();});
    $('promotionDialog').addEventListener('cancel',()=>{promotionMove=null;});
    $('reveal').addEventListener('click', () => { showEnd = !showEnd; render(); });
    $('retryAI').addEventListener('click', () => { cancelAI(); scheduleAI(); });
    $('settingsJump').addEventListener('click', () => { $('settings').scrollIntoView({ behavior: 'smooth', block: 'start' }); $('settings').focus({ preventScroll: true }); });
    for (const id of ['rows', 'pawnCount']) $(id).addEventListener('change', () => { if (game.phase === 'setup') freshGame(); });
    for (const id of ['level', 'first', 'reuse', 'promotion', 'try', 'scout']) $(id).addEventListener('change', () => {
      if (game.phase !== 'setup') return;
      Object.assign(game, readOptions()); saveGame(); render();
    });
    window.addEventListener('pagehide', saveGame);
    document.addEventListener('visibilitychange', () => { if (document.hidden) saveGame(); });
    render(); $('startupNotice').hidden = true;
    if (game.phase === 'play' && game.turn === 1) scheduleAI();
  }
  try { init(); }
  catch (err) {
    console.error('Game initialization failed', err);
    $('startupNotice').hidden = false;
    $('startupNotice').querySelector('strong').textContent = 'この表示ではゲームを開始できませんでした。';
  }
}());
