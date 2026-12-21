#!/bin/bash
# supervising wrapper for pairs3: restart after a hang (exit 3) in 10 s, after a pause (RAM guard) or a held lock in 10 min;
# stop when the engine printed DONE or the file ENGINE_STOP exists. engine.lock keeps a single engine running.
cd "$(dirname "$0")"
while true; do
  [ -e ENGINE_STOP ] && { echo "$(date +%T) supervisor: ENGINE_STOP" >> pairs3.log; break; }
  python pairs3.py 16 --target rf2 --dominance >> pairs3.log 2>&1; rc=$?
  echo "$(date +%T) pairs3 exit $rc" >> pairs3.log
  tail -3 pairs3.log | grep -qx "DONE" && break
  if [ $rc -eq 3 ]; then sleep 10; else sleep 600; fi
done
