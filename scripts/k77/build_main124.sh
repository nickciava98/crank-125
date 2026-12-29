#!/bin/zsh
# Riga 12, L15 a 124: compila il certificato del livello 5 (native_decide di relOK e cert5, quest'ultimo nella forma
# veloce cert5F) ed enuncia L15_124. Riprendibile: lake ricompila solo ciò che manca. Uscita in scripts/k77/build_main124.log
cd ${0:a:h}/../../lean-l15
echo "partenza $(date)"
nice -n 5 /usr/bin/time -l lake build L15.Main124
rc=$?
echo "fine $(date) exit $rc"
