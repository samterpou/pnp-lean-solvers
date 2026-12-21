#!/bin/bash
# supervisor for gpu_worker: restart after a crash (max 5 quick failures in a row); stop on GPU_STOP or "no uncovered pairs"
cd "$(dirname "$0")"; fails=0
while [ ! -e GPU_STOP ] && [ $fails -lt 5 ]; do
  s=$(date +%s); python gpu_worker3.py >> gpu_worker.log 2>&1; rc=$?
  echo "$(date +%T) gpu_worker exit $rc" >> gpu_worker.log
  tail -3 gpu_worker.log | grep -q "no uncovered pairs" && break
  [ $(( $(date +%s) - s )) -lt 600 ] && fails=$((fails+1)) || fails=0
  sleep 60
done
