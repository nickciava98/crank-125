import Crank.K125.A6Red
import Crank.K125.A6Parts
import Crank.K125.A6FParts
/-! # K125, automata with 6 states: the certificate

The 50 parts `A6F.f000 … f049` (facts on every transition code) and the 200 parts `A6P.p000 … p199` (the checker on
every code) cover `0 … 6^12 - 1` (`cover`); `auto6_of_check` turns them into the theorem. -/
namespace Crank.K125.A6Cert
open CrankFast CrankFast.A6Norm Crank.K125.A6Red

theorem cover (P : ℕ → Prop) (L T : ℕ) (hL : 0 < L)
    (h : ∀ i, i * L < T → ∀ j < min L (T - i * L), P (i * L + j)) : ∀ c < T, P c := by
  intro c hc
  have hc' : c = c / L * L + c % L := (Nat.div_add_mod' c L).symm
  rw [hc']
  refine h (c / L) (by have := Nat.mod_lt c hL; omega) (c % L) ?_
  rw [Nat.lt_min]; exact ⟨Nat.mod_lt c hL, by have := Nat.div_add_mod' c L; omega⟩

theorem facts_part : ∀ i, i < 50 → factsRange6 (i * 43535647) (min 43535647 (6 ^ 12 - i * 43535647)) = true
  | 0, _ => Crank.K125.A6F.f000
  | 1, _ => Crank.K125.A6F.f001
  | 2, _ => Crank.K125.A6F.f002
  | 3, _ => Crank.K125.A6F.f003
  | 4, _ => Crank.K125.A6F.f004
  | 5, _ => Crank.K125.A6F.f005
  | 6, _ => Crank.K125.A6F.f006
  | 7, _ => Crank.K125.A6F.f007
  | 8, _ => Crank.K125.A6F.f008
  | 9, _ => Crank.K125.A6F.f009
  | 10, _ => Crank.K125.A6F.f010
  | 11, _ => Crank.K125.A6F.f011
  | 12, _ => Crank.K125.A6F.f012
  | 13, _ => Crank.K125.A6F.f013
  | 14, _ => Crank.K125.A6F.f014
  | 15, _ => Crank.K125.A6F.f015
  | 16, _ => Crank.K125.A6F.f016
  | 17, _ => Crank.K125.A6F.f017
  | 18, _ => Crank.K125.A6F.f018
  | 19, _ => Crank.K125.A6F.f019
  | 20, _ => Crank.K125.A6F.f020
  | 21, _ => Crank.K125.A6F.f021
  | 22, _ => Crank.K125.A6F.f022
  | 23, _ => Crank.K125.A6F.f023
  | 24, _ => Crank.K125.A6F.f024
  | 25, _ => Crank.K125.A6F.f025
  | 26, _ => Crank.K125.A6F.f026
  | 27, _ => Crank.K125.A6F.f027
  | 28, _ => Crank.K125.A6F.f028
  | 29, _ => Crank.K125.A6F.f029
  | 30, _ => Crank.K125.A6F.f030
  | 31, _ => Crank.K125.A6F.f031
  | 32, _ => Crank.K125.A6F.f032
  | 33, _ => Crank.K125.A6F.f033
  | 34, _ => Crank.K125.A6F.f034
  | 35, _ => Crank.K125.A6F.f035
  | 36, _ => Crank.K125.A6F.f036
  | 37, _ => Crank.K125.A6F.f037
  | 38, _ => Crank.K125.A6F.f038
  | 39, _ => Crank.K125.A6F.f039
  | 40, _ => Crank.K125.A6F.f040
  | 41, _ => Crank.K125.A6F.f041
  | 42, _ => Crank.K125.A6F.f042
  | 43, _ => Crank.K125.A6F.f043
  | 44, _ => Crank.K125.A6F.f044
  | 45, _ => Crank.K125.A6F.f045
  | 46, _ => Crank.K125.A6F.f046
  | 47, _ => Crank.K125.A6F.f047
  | 48, _ => Crank.K125.A6F.f048
  | 49, _ => Crank.K125.A6F.f049
  | _ + 50, h => absurd h (by omega)

theorem check_part : ∀ i, i < 200 → A6Run.checkRange6 (i * 10883912) (min 10883912 (6 ^ 12 - i * 10883912)) = true
  | 0, _ => Crank.K125.A6P.p000
  | 1, _ => Crank.K125.A6P.p001
  | 2, _ => Crank.K125.A6P.p002
  | 3, _ => Crank.K125.A6P.p003
  | 4, _ => Crank.K125.A6P.p004
  | 5, _ => Crank.K125.A6P.p005
  | 6, _ => Crank.K125.A6P.p006
  | 7, _ => Crank.K125.A6P.p007
  | 8, _ => Crank.K125.A6P.p008
  | 9, _ => Crank.K125.A6P.p009
  | 10, _ => Crank.K125.A6P.p010
  | 11, _ => Crank.K125.A6P.p011
  | 12, _ => Crank.K125.A6P.p012
  | 13, _ => Crank.K125.A6P.p013
  | 14, _ => Crank.K125.A6P.p014
  | 15, _ => Crank.K125.A6P.p015
  | 16, _ => Crank.K125.A6P.p016
  | 17, _ => Crank.K125.A6P.p017
  | 18, _ => Crank.K125.A6P.p018
  | 19, _ => Crank.K125.A6P.p019
  | 20, _ => Crank.K125.A6P.p020
  | 21, _ => Crank.K125.A6P.p021
  | 22, _ => Crank.K125.A6P.p022
  | 23, _ => Crank.K125.A6P.p023
  | 24, _ => Crank.K125.A6P.p024
  | 25, _ => Crank.K125.A6P.p025
  | 26, _ => Crank.K125.A6P.p026
  | 27, _ => Crank.K125.A6P.p027
  | 28, _ => Crank.K125.A6P.p028
  | 29, _ => Crank.K125.A6P.p029
  | 30, _ => Crank.K125.A6P.p030
  | 31, _ => Crank.K125.A6P.p031
  | 32, _ => Crank.K125.A6P.p032
  | 33, _ => Crank.K125.A6P.p033
  | 34, _ => Crank.K125.A6P.p034
  | 35, _ => Crank.K125.A6P.p035
  | 36, _ => Crank.K125.A6P.p036
  | 37, _ => Crank.K125.A6P.p037
  | 38, _ => Crank.K125.A6P.p038
  | 39, _ => Crank.K125.A6P.p039
  | 40, _ => Crank.K125.A6P.p040
  | 41, _ => Crank.K125.A6P.p041
  | 42, _ => Crank.K125.A6P.p042
  | 43, _ => Crank.K125.A6P.p043
  | 44, _ => Crank.K125.A6P.p044
  | 45, _ => Crank.K125.A6P.p045
  | 46, _ => Crank.K125.A6P.p046
  | 47, _ => Crank.K125.A6P.p047
  | 48, _ => Crank.K125.A6P.p048
  | 49, _ => Crank.K125.A6P.p049
  | 50, _ => Crank.K125.A6P.p050
  | 51, _ => Crank.K125.A6P.p051
  | 52, _ => Crank.K125.A6P.p052
  | 53, _ => Crank.K125.A6P.p053
  | 54, _ => Crank.K125.A6P.p054
  | 55, _ => Crank.K125.A6P.p055
  | 56, _ => Crank.K125.A6P.p056
  | 57, _ => Crank.K125.A6P.p057
  | 58, _ => Crank.K125.A6P.p058
  | 59, _ => Crank.K125.A6P.p059
  | 60, _ => Crank.K125.A6P.p060
  | 61, _ => Crank.K125.A6P.p061
  | 62, _ => Crank.K125.A6P.p062
  | 63, _ => Crank.K125.A6P.p063
  | 64, _ => Crank.K125.A6P.p064
  | 65, _ => Crank.K125.A6P.p065
  | 66, _ => Crank.K125.A6P.p066
  | 67, _ => Crank.K125.A6P.p067
  | 68, _ => Crank.K125.A6P.p068
  | 69, _ => Crank.K125.A6P.p069
  | 70, _ => Crank.K125.A6P.p070
  | 71, _ => Crank.K125.A6P.p071
  | 72, _ => Crank.K125.A6P.p072
  | 73, _ => Crank.K125.A6P.p073
  | 74, _ => Crank.K125.A6P.p074
  | 75, _ => Crank.K125.A6P.p075
  | 76, _ => Crank.K125.A6P.p076
  | 77, _ => Crank.K125.A6P.p077
  | 78, _ => Crank.K125.A6P.p078
  | 79, _ => Crank.K125.A6P.p079
  | 80, _ => Crank.K125.A6P.p080
  | 81, _ => Crank.K125.A6P.p081
  | 82, _ => Crank.K125.A6P.p082
  | 83, _ => Crank.K125.A6P.p083
  | 84, _ => Crank.K125.A6P.p084
  | 85, _ => Crank.K125.A6P.p085
  | 86, _ => Crank.K125.A6P.p086
  | 87, _ => Crank.K125.A6P.p087
  | 88, _ => Crank.K125.A6P.p088
  | 89, _ => Crank.K125.A6P.p089
  | 90, _ => Crank.K125.A6P.p090
  | 91, _ => Crank.K125.A6P.p091
  | 92, _ => Crank.K125.A6P.p092
  | 93, _ => Crank.K125.A6P.p093
  | 94, _ => Crank.K125.A6P.p094
  | 95, _ => Crank.K125.A6P.p095
  | 96, _ => Crank.K125.A6P.p096
  | 97, _ => Crank.K125.A6P.p097
  | 98, _ => Crank.K125.A6P.p098
  | 99, _ => Crank.K125.A6P.p099
  | 100, _ => Crank.K125.A6P.p100
  | 101, _ => Crank.K125.A6P.p101
  | 102, _ => Crank.K125.A6P.p102
  | 103, _ => Crank.K125.A6P.p103
  | 104, _ => Crank.K125.A6P.p104
  | 105, _ => Crank.K125.A6P.p105
  | 106, _ => Crank.K125.A6P.p106
  | 107, _ => Crank.K125.A6P.p107
  | 108, _ => Crank.K125.A6P.p108
  | 109, _ => Crank.K125.A6P.p109
  | 110, _ => Crank.K125.A6P.p110
  | 111, _ => Crank.K125.A6P.p111
  | 112, _ => Crank.K125.A6P.p112
  | 113, _ => Crank.K125.A6P.p113
  | 114, _ => Crank.K125.A6P.p114
  | 115, _ => Crank.K125.A6P.p115
  | 116, _ => Crank.K125.A6P.p116
  | 117, _ => Crank.K125.A6P.p117
  | 118, _ => Crank.K125.A6P.p118
  | 119, _ => Crank.K125.A6P.p119
  | 120, _ => Crank.K125.A6P.p120
  | 121, _ => Crank.K125.A6P.p121
  | 122, _ => Crank.K125.A6P.p122
  | 123, _ => Crank.K125.A6P.p123
  | 124, _ => Crank.K125.A6P.p124
  | 125, _ => Crank.K125.A6P.p125
  | 126, _ => Crank.K125.A6P.p126
  | 127, _ => Crank.K125.A6P.p127
  | 128, _ => Crank.K125.A6P.p128
  | 129, _ => Crank.K125.A6P.p129
  | 130, _ => Crank.K125.A6P.p130
  | 131, _ => Crank.K125.A6P.p131
  | 132, _ => Crank.K125.A6P.p132
  | 133, _ => Crank.K125.A6P.p133
  | 134, _ => Crank.K125.A6P.p134
  | 135, _ => Crank.K125.A6P.p135
  | 136, _ => Crank.K125.A6P.p136
  | 137, _ => Crank.K125.A6P.p137
  | 138, _ => Crank.K125.A6P.p138
  | 139, _ => Crank.K125.A6P.p139
  | 140, _ => Crank.K125.A6P.p140
  | 141, _ => Crank.K125.A6P.p141
  | 142, _ => Crank.K125.A6P.p142
  | 143, _ => Crank.K125.A6P.p143
  | 144, _ => Crank.K125.A6P.p144
  | 145, _ => Crank.K125.A6P.p145
  | 146, _ => Crank.K125.A6P.p146
  | 147, _ => Crank.K125.A6P.p147
  | 148, _ => Crank.K125.A6P.p148
  | 149, _ => Crank.K125.A6P.p149
  | 150, _ => Crank.K125.A6P.p150
  | 151, _ => Crank.K125.A6P.p151
  | 152, _ => Crank.K125.A6P.p152
  | 153, _ => Crank.K125.A6P.p153
  | 154, _ => Crank.K125.A6P.p154
  | 155, _ => Crank.K125.A6P.p155
  | 156, _ => Crank.K125.A6P.p156
  | 157, _ => Crank.K125.A6P.p157
  | 158, _ => Crank.K125.A6P.p158
  | 159, _ => Crank.K125.A6P.p159
  | 160, _ => Crank.K125.A6P.p160
  | 161, _ => Crank.K125.A6P.p161
  | 162, _ => Crank.K125.A6P.p162
  | 163, _ => Crank.K125.A6P.p163
  | 164, _ => Crank.K125.A6P.p164
  | 165, _ => Crank.K125.A6P.p165
  | 166, _ => Crank.K125.A6P.p166
  | 167, _ => Crank.K125.A6P.p167
  | 168, _ => Crank.K125.A6P.p168
  | 169, _ => Crank.K125.A6P.p169
  | 170, _ => Crank.K125.A6P.p170
  | 171, _ => Crank.K125.A6P.p171
  | 172, _ => Crank.K125.A6P.p172
  | 173, _ => Crank.K125.A6P.p173
  | 174, _ => Crank.K125.A6P.p174
  | 175, _ => Crank.K125.A6P.p175
  | 176, _ => Crank.K125.A6P.p176
  | 177, _ => Crank.K125.A6P.p177
  | 178, _ => Crank.K125.A6P.p178
  | 179, _ => Crank.K125.A6P.p179
  | 180, _ => Crank.K125.A6P.p180
  | 181, _ => Crank.K125.A6P.p181
  | 182, _ => Crank.K125.A6P.p182
  | 183, _ => Crank.K125.A6P.p183
  | 184, _ => Crank.K125.A6P.p184
  | 185, _ => Crank.K125.A6P.p185
  | 186, _ => Crank.K125.A6P.p186
  | 187, _ => Crank.K125.A6P.p187
  | 188, _ => Crank.K125.A6P.p188
  | 189, _ => Crank.K125.A6P.p189
  | 190, _ => Crank.K125.A6P.p190
  | 191, _ => Crank.K125.A6P.p191
  | 192, _ => Crank.K125.A6P.p192
  | 193, _ => Crank.K125.A6P.p193
  | 194, _ => Crank.K125.A6P.p194
  | 195, _ => Crank.K125.A6P.p195
  | 196, _ => Crank.K125.A6P.p196
  | 197, _ => Crank.K125.A6P.p197
  | 198, _ => Crank.K125.A6P.p198
  | 199, _ => Crank.K125.A6P.p199
  | _ + 200, h => absurd h (by omega)

theorem facts_all : ∀ c < 6 ^ 12, facts6 c = true :=
  cover _ 43535647 _ (by norm_num) fun i hi j hj =>
    factsRange6_spec _ _ (facts_part i (by norm_num at hi; omega)) j hj

theorem check_all : ∀ c < 6 ^ 12, A6Run.checkCode6 c = true :=
  cover _ 10883912 _ (by norm_num) fun i hi j hj =>
    checkRange6_spec _ _ (check_part i (by norm_num at hi; omega)) j hj

/-- **Theorem A6.** No additive automaton with at most 6 states on the letters `1, 2` (weights in `ℤ/5`), read from
the left or from the right, has a statistic equidistributed mod 5 on `E_124`. -/
theorem auto6_cert (δ : Fin 6 → Fin 2 → Fin 6) (a : Fin 6 → Fin 2 → ZMod 5) (f : Fin 6 → ZMod 5) :
    ¬ Equi (fun r : Fin 5 => ((Auto.E124.filter (fun w => (AutoK.stat δ a f w).val = r)).length : ℤ)) ∧
    ¬ Equi (fun r : Fin 5 => ((Auto.E124.filter (fun w => (AutoK.stat δ a f w.reverse).val = r)).length : ℤ)) :=
  auto6_of_check facts_all check_all δ a f

/-- **Theorem A6, any number of states `≤ 6`** (A5 included): the smaller tables sit inside 6 states. -/
theorem auto_le6_cert {s : ℕ} (hs : s + 1 ≤ 6) (δ : Fin (s + 1) → Fin 2 → Fin (s + 1))
    (a : Fin (s + 1) → Fin 2 → ZMod 5) (f : Fin (s + 1) → ZMod 5) :
    ¬ Equi (fun r : Fin 5 => ((Auto.E124.filter (fun w => (AutoK.stat δ a f w).val = r)).length : ℤ)) ∧
    ¬ Equi (fun r : Fin 5 => ((Auto.E124.filter (fun w => (AutoK.stat δ a f w.reverse).val = r)).length : ℤ)) :=
  auto_le6 auto6_cert hs δ a f

end Crank.K125.A6Cert
