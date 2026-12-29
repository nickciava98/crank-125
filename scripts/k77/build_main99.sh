#!/bin/zsh
# Riga 12, L15 a 99: compila il certificato del livello 5 (native_decide di relOK e cert5) ed enuncia L15_99.
# Riprendibile: lake ricompila solo ciò che manca. Uscita in scripts/k77/build_main99.log
cd ${0:a:h}/../../lean-l15
/usr/bin/time -l lake build L15.Main99
