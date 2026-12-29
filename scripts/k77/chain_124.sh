#!/bin/zsh
# Riga 12, L15: quando finisce run_c25.sh 99 (PID passato come argomento) parte run_c25v2.sh 124 1 (FinalN124 solo se tutti i 44 gruppi hanno exit 0).
# Un lavoratore per volta: un gruppo cert25cntG con K = 4 occupa 13,8 GB (G5 a 99); un secondo lavoratore solo con la RAM libera
# (fine di A6, di Cert5N124 e della verifica k16), aggiungendolo a mano con un secondo run_c25.sh in un giro successivo.
D=${0:a:h}
echo "partenza $(date): aspetto il PID $1 (run_c25.sh 99)"
while kill -0 $1 2>/dev/null; do sleep 120; done
echo "run_c25.sh 99 finito $(date); esito: $(grep -c ' exit 0 ' $D/c25_99_done.log) gruppi con exit 0; $(grep FinalN99 $D/c25_99_run.log | tail -1)"
zsh $D/run_c25v2.sh 124 1
echo "fine $(date)"
