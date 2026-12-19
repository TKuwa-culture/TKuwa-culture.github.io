'use strict';
importScripts('./engine.65c32209d3aa.js');
self.onmessage = function (event) { try { self.postMessage(expertEngine(event.data)); } catch (error) { self.postMessage({error:String(error)}); } };
