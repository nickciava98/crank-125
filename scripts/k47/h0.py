"""k47: Lemma H0, c3 di Garvan (ctk.garvan_c3) nulla su ogni 5-nucleo: controllo su tutti i nuclei di taglia <= 1000."""
import sys
from collections import Counter
R = (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "")
sys.path.insert(0, R + "/toolkit")
import ctk
C = Counter(ctk.garvan_c3(list(ctk.from_abacus(list(c), [()] * 5, 5)), 5) for size, c in ctk.cores_upto(5, 1000))
print("valori di c3 sui 5-nuclei di taglia <= 1000:", dict(C))
