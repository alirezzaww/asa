#!/bin/bash
mkdir -p /logs/verifier
cd /tests
mkdir -p .lake
ln -sfn /lake/.lake/packages .lake/packages
ln -sfn /lake/lake-manifest.json lake-manifest.json
lake build check
python3 test_outputs.py
if [ $? -eq 0 ]; then
  echo 1 > /logs/verifier/reward.txt
else
  echo 0 > /logs/verifier/reward.txt
fi
