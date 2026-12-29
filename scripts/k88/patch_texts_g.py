# Giro 81, riga 12: allinea articolo e preprint a G99/G124 e L15 a 99 in Lean. Da lanciare solo con g_axioms.log a exit 0.
from pathlib import Path
ROOT = Path(__file__).resolve().parents[3]
art = ROOT / 'pubblicazione' / 'article.tex'
pre = ROOT / 'preprint' / '58-modulo125.md'

s = art.read_text()
old = r"""the three levels (one implementation only).
\end{compresult}"""
new = r"""the three levels (one implementation only). At $n=99$ and $n=124$ the result is a Lean theorem
(\code{GT.G99\_final}, \code{GT.G124\_final}, project \code{lean-pi}): the law through Littlewood's decomposition, the
vanishing of the character sums forced by equidistribution, the reduction to canonical vectors up to units and
permutations of $b$ and the soundness of the three levels are proved with the standard axioms only
(\code{GT.G\_of\_cert}); the computation uses two primes $P<2^{28}$.
\end{compresult}"""
assert s.count(old) == 1
s = s.replace(old, new)
old = r"""lifts of each line).
\end{compresult}"""
new = r"""lifts of each line). At $n=99$ the result is a Lean theorem (\code{L15.L15\_99\_final}, project \code{lean-l15}); at
$n=124$ the Lean computation was still running when this version was prepared.
\end{compresult}"""
assert s.count(old) == 1
s = s.replace(old, new)
old = r"""Computational result~\ref{cr:A5}, $s\le2$ & \lc{Crank.K125.Auto.auto_cert} & 3 \lc{native_decide}\\"""
new = old + r"""
Computational result~\ref{cr:G}, certificate $\Rightarrow$ statement & \lc{GT.G_of_cert} & none\\
Computational result~\ref{cr:G}, $n=99$, $124$ & \lc{GT.G99_final}, \lc{G124_final} & 50 \lc{native_decide} each\\
Computational result~\ref{cr:L15}, $n=99$ & \lc{L15.L15_99_final} & 57 \lc{native_decide}\\"""
assert s.count(old) == 1
s = s.replace(old, new)
art.write_text(s)

p = pre.read_text()
old = "i certificati a 99 e 124 non sono ancora controllati da Lean."
new = ("il certificato a 99 è controllato da Lean (`L15.L15_99_final`, 17/12: assiomi standard e 57 `native_decide`), "
       "quello a 124 è in calcolo.")
assert p.count(old) == 1
p = p.replace(old, new)
old = """non nulli con altri due primi)."""
new = old + """ In Lean (17/12, `lean-pi/`, `Pi/G*.lean`) è un teorema a $n = 99$ e $n = 124$ (`GT.G99_final`,
`GT.G124_final`): la legge per decomposizione di Littlewood, l'annullarsi delle somme di caratteri, la riduzione ai
vettori canonici (unità e permutazioni di $b$) e la correttezza dei tre livelli sono dimostrate con i soli assiomi
standard (`GT.G_of_cert`); il calcolo usa due primi $P<2^{28}$ (50 `native_decide` per $n$)."""
assert p.count(old) == 1, p.count(old)
p = p.replace(old, new)
pre.write_text(p)
print('ok')
