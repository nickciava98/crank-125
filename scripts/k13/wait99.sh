until [ $(cat z99/log_*.txt 2>/dev/null | wc -l) -ge 31 ]; do sleep 10; done; cat z99/log_*.txt
