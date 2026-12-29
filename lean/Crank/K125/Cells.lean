import Mathlib
/-! # K125: the cell certificate (round 43, 14/12/2026)

A statistic that factors through a map `P_n → C` into finitely many cells is equidistributed in `B` classes only
if the cells split into `B` groups of total `t = p(n)/B`. In particular, for every cell `c`, `t - |c|` is the
sum of the sizes of a set of other cells. `no_grouping` turns a failure of this subset sum, checked by the bit mask
`reach` (correct by `reach_spec`), into the impossibility.

Instance `forms124`: the 650 cells `([ω = 0], λ₁, ℓ, ω, g) mod 5` of the partitions of 124 (sizes `cells124`,
exact law from `scripts/k34/forms_law.py`, equal to the C enumeration `scripts/k02/penum`; the law itself is not
computed in Lean). The largest cell has 14 859 669 partitions and `22 735 524 - 14 859 669` is not a sum of other
cells, so no function of these cells is equidistributed mod 125 on `P_124`. -/
namespace Crank.K125.Cells
open Finset

/-- Subset sums `≤ r` of the values `w i`, `i ∈ L`, as a bit mask. -/
def reach {ι : Type*} (w : ι → ℕ) (r : ℕ) : List ι → ℕ
  | [] => 1
  | a :: L => (reach w r L ||| (reach w r L <<< w a)) % 2 ^ (r + 1)

theorem sums_cons {ι : Type*} [DecidableEq ι] (w : ι → ℕ) (a : ι) (L : List ι) (ha : a ∉ L) (s : ℕ) :
    (∃ T ⊆ (a :: L).toFinset, ∑ i ∈ T, w i = s) ↔
      (∃ T ⊆ L.toFinset, ∑ i ∈ T, w i = s) ∨ (w a ≤ s ∧ ∃ T ⊆ L.toFinset, ∑ i ∈ T, w i = s - w a) := by
  have haL : a ∉ L.toFinset := by simpa using ha
  constructor
  · rintro ⟨T, hT, hs⟩
    by_cases haT : a ∈ T
    · right
      rw [← Finset.add_sum_erase T w haT] at hs
      refine ⟨by omega, T.erase a, fun x hx => ?_, by omega⟩
      have hx' := Finset.mem_of_mem_erase hx
      have hxa := Finset.ne_of_mem_erase hx
      have := hT hx'
      simp only [List.toFinset_cons, Finset.mem_insert] at this
      exact this.resolve_left hxa
    · left
      refine ⟨T, fun x hx => ?_, hs⟩
      have := hT hx
      simp only [List.toFinset_cons, Finset.mem_insert] at this
      exact this.resolve_left (fun h => haT (h ▸ hx))
  · rintro (⟨T, hT, hs⟩ | ⟨hle, T, hT, hs⟩)
    · exact ⟨T, hT.trans (by simp [Finset.subset_insert]), hs⟩
    · refine ⟨insert a T, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert] at hx
        simp only [List.toFinset_cons, Finset.mem_insert]
        rcases hx with h | h
        · exact Or.inl h
        · exact Or.inr (hT h)
      · rw [Finset.sum_insert (fun h => haL (hT h)), hs]; omega

theorem reach_spec {ι : Type*} [DecidableEq ι] (w : ι → ℕ) (r : ℕ) :
    ∀ (L : List ι), L.Nodup → ∀ s, s ≤ r →
      ((reach w r L).testBit s = true ↔ ∃ T ⊆ L.toFinset, ∑ i ∈ T, w i = s)
  | [], _, s, _ => by
    simp only [reach, List.toFinset_nil, Finset.subset_empty, exists_eq_left, Finset.sum_empty]
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero, eq_comm]
  | a :: L, hnd, s, hs => by
    have ha : a ∉ L := (List.nodup_cons.mp hnd).1
    have hL := (List.nodup_cons.mp hnd).2
    rw [sums_cons w a L ha s, reach, Nat.testBit_mod_two_pow, Nat.testBit_lor, Nat.testBit_shiftLeft]
    have hs' : s < r + 1 := Nat.lt_succ_of_le hs
    simp only [hs', decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rw [reach_spec w r L hL s hs]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, (reach_spec w r L hL (s - w a) (by omega)).mp h2⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, (reach_spec w r L hL (s - w a) (by omega)).mpr h2⟩

/-- **Cell certificate.** If `t - w c` is not a sum of other cells (or `w c > t`), no map `φ` of the cells to
`B` classes has every class of total `t`. -/
theorem no_grouping {k B : ℕ} (w : Fin k → ℕ) (t : ℕ) (c : Fin k)
    (hcert : w c ≤ t → (reach w (t - w c) ((List.finRange k).filter (· ≠ c))).testBit (t - w c) = false) :
    ¬ ∃ φ : Fin k → Fin B, ∀ b, ∑ i ∈ univ.filter (fun i => φ i = b), w i = t := by
  rintro ⟨φ, hφ⟩
  have hsum := hφ (φ c)
  have hcS : c ∈ univ.filter (fun i => φ i = φ c) := by simp
  rw [← Finset.add_sum_erase _ w hcS] at hsum
  have hle : w c ≤ t := by omega
  have hnd : ((List.finRange k).filter (· ≠ c)).Nodup := (List.nodup_finRange k).filter _
  have hspec := reach_spec w (t - w c) _ hnd (t - w c) le_rfl
  have hT : ∃ T ⊆ ((List.finRange k).filter (· ≠ c)).toFinset, ∑ i ∈ T, w i = t - w c := by
    refine ⟨(univ.filter (fun i => φ i = φ c)).erase c, fun x hx => ?_, by omega⟩
    simp [Finset.ne_of_mem_erase hx]
  have := hspec.mpr hT
  rw [hcert hle] at this
  exact Bool.false_ne_true this

/-- Sizes of the 650 nonempty cells `([ω = 0], λ₁, ℓ, ω, g) mod 5` of the partitions of 124, largest first. -/
def cells124 : List ℕ := [14859669, 14584014, 14443652, 14332358, 14193297, 14104364, 13964925, 13900105, 13759767, 13575722, 13472879, 13463305, 13439808, 13419904, 13351347, 12770003, 12766239, 12761561, 12752610, 12742761, 12235969, 12234059, 12233649, 12232502, 12232418, 11592034, 11591786, 11591698, 11591266, 11591243, 11590240, 11590048, 11589091, 11588853, 11588220, 11584372, 11584285, 11583310, 11583160, 11582560, 11581373, 11580406, 11580143, 11578595, 11578419, 11577683, 11577229, 11576143, 11575381, 11574721, 7049316, 6772258, 6536284, 6521231, 6393522, 6294807, 6257951, 6142577, 6111995, 6090846, 6003878, 5916891, 5875381, 5836168, 5825383, 5776127, 5770932, 5766720, 5759823, 5713392, 5651652, 5626026, 5581681, 5574039, 5551931, 5527578, 5499571, 5498299, 5493102, 5488732, 5484748, 5456665, 5399822, 5378498, 5351414, 5299150, 5262002, 5247752, 5247240, 5241096, 5231482, 5230253, 5224862, 5214049, 5206546, 5203060, 5194023, 5147949, 5138253, 5128035, 5119030, 5096656, 5083748, 5071559, 5067569, 5042267, 5016583, 5010786, 5009106, 5007323, 5001480, 4990130, 4978196, 4973214, 4963970, 4937633, 4925826, 4899156, 4866962, 4861809, 4840433, 4822212, 4821587, 4809843, 4809368, 4805208, 4797504, 4796328, 4772275, 4767714, 4747569, 4744605, 4738195, 4736237, 4733960, 4733908, 4718814, 4693313, 4692310, 4686055, 4676393, 4670570, 4667815, 4665579, 4660581, 4650874, 4647253, 4638124, 4629423, 4598168, 4594350, 4588478, 4587584, 4587558, 4574532, 4573769, 4573301, 4572078, 4560813, 4547622, 4540427, 4530620, 4518680, 4510606, 4484528, 4460886, 4449145, 4434527, 4423954, 4423499, 4422707, 4420746, 4419494, 4391480, 4391340, 4387035, 4385380, 4383716, 4381744, 4369933, 4361313, 4360495, 4348557, 4347261, 4334680, 4334137, 4333549, 4323552, 4321746, 4321323, 4317227, 4312107, 4306930, 4305164, 4304759, 4297091, 4295611, 4290662, 4283606, 4259187, 4257261, 4251799, 4242892, 4218872, 4198166, 4158762, 4156364, 4153804, 4152422, 4151486, 4147751, 4145956, 4144648, 4143446, 4143427, 4143377, 4140993, 4139608, 4135466, 4134789, 4132740, 4131589, 4130435, 4126406, 4122945, 4119053, 4116003, 4111973, 4083729, 4081638, 4074266, 4071462, 4067074, 4060867, 4056841, 4052858, 4051658, 4045662, 4044990, 4000479, 3999286, 3998427, 3996070, 3994150, 3992639, 3989704, 3975366, 3969772, 3966589, 3960462, 3958853, 3947974, 3937053, 3924654, 3917708, 3913980, 3907567, 3902032, 3901928, 3901628, 3893997, 3893717, 3891693, 3891564, 3891150, 3890479, 3890461, 3889603, 3884759, 3884204, 3883986, 3883536, 3881684, 3881304, 3879946, 3878968, 3878269, 3871107, 3868805, 3854435, 3849889, 3849742, 3844992, 3841021, 3833821, 3824089, 3819327, 3819139, 3809495, 3804462, 3800922, 3796387, 3783891, 3776676, 3751445, 3751140, 3750801, 3744538, 3741763, 3740951, 3734529, 3733610, 3719853, 3717796, 3713530, 3707415, 3703529, 3691647, 3685245, 3683852, 3679452, 3674982, 3674618, 3667954, 3666700, 3666016, 3663847, 3662677, 3660645, 3658717, 3657612, 3654024, 3652224, 3640928, 3640636, 3636873, 3629999, 3623492, 3619826, 3616633, 3615907, 3615278, 3613013, 3608270, 3607227, 3604811, 3604792, 3597869, 3596576, 3594145, 3593732, 3593236, 3589159, 3586091, 3582949, 3573151, 3568619, 3566515, 3563962, 3563524, 3563476, 3562623, 3556131, 3552878, 3550156, 3549324, 3546273, 3543640, 3543219, 3541674, 3535424, 3534685, 3533371, 3531289, 3526638, 3525556, 3524329, 3523818, 3519129, 3517641, 3513981, 3513414, 3506233, 3504282, 3497396, 3494503, 3484353, 3483917, 3476004, 3471680, 3470849, 3470138, 3469375, 3468639, 3467687, 3466824, 3465770, 3464645, 3463245, 3462599, 3460535, 3458139, 3457738, 3456288, 3453915, 3453675, 3452104, 3446847, 3441207, 3436594, 3435540, 3427253, 3420857, 3417348, 3416940, 3411572, 3410386, 3409809, 3409140, 3407619, 3407392, 3406578, 3405306, 3403426, 3401599, 3398327, 3397814, 3397041, 3396032, 3394281, 3389493, 3388997, 3385966, 3378239, 3376280, 3376038, 3373258, 3369387, 3367624, 3361752, 3360220, 3357600, 3357065, 3355689, 3353412, 3352983, 3345417, 3337828, 3335821, 3334873, 3333891, 3332698, 3331770, 3330044, 3327448, 3321978, 3317370, 3316596, 3315235, 3312214, 3311643, 3311017, 3309984, 3307743, 3306693, 3305717, 3304771, 3304602, 3304233, 3300615, 3299107, 3297971, 3292625, 3292554, 3287678, 3287587, 3287087, 3286905, 3286495, 3286194, 3284563, 3280151, 3279365, 3273721, 3270419, 3266678, 3266004, 3262336, 3259337, 3247510, 3242463, 3241108, 3237579, 3236544, 3236142, 3234043, 3233672, 3233292, 3231923, 3222260, 3217050, 3134614, 3131273, 3131028, 3129048, 3127639, 3127552, 3125053, 3124603, 3124142, 3122453, 3120857, 3119794, 3109613, 3103386, 3078555, 3076564, 3074977, 3073771, 3072966, 3047818, 3039374, 3038480, 3034545, 3027428, 3027011, 3026821, 3017294, 3017161, 3008515, 3006527, 2993718, 2991429, 2985659, 2981752, 2972691, 2927224, 2920423, 2915527, 2911000, 2906468, 2905136, 2904967, 2904217, 2901019, 2900862, 2893759, 2892495, 2888987, 2888779, 2888184, 2887984, 2887050, 2885575, 2884347, 2883308, 2882126, 2881512, 2877544, 2877105, 2876842, 2874196, 2873862, 2873238, 2871942, 2871891, 2870575, 2870239, 2868809, 2867942, 2866974, 2860369, 2859482, 2858931, 2855479, 2854759, 2854749, 2852723, 2852701, 2848910, 2843918, 2843116, 2838949, 2838283, 2836182, 2833607, 2833177, 2829029, 2827581, 2825856, 2796998, 2796231, 2791871, 2790879, 2788759, 2344144, 2341522, 2340072, 2338428, 2337406, 2336216, 2335711, 2334842, 2331585, 2331360, 2331026, 2329950, 2324708, 2323388, 2321103, 2320091, 2319143, 2315951, 2314090, 2309595, 2259224, 2257414, 2256878, 2255113, 2254183, 2253289, 2252871, 2252073, 2251498, 2250981, 2243466, 2242731, 2240345, 2239351, 2238516, 2237568, 2236757, 2232954, 2232756, 2232729, 2231934, 2229908, 2229703, 2227875, 2226896, 1821574, 1820696, 1818722, 1817533, 1817376, 1815259, 1815129, 1812557, 1810644, 1810579, 1810168, 1808589, 1808243, 1808197, 1807152, 1806641, 1806061, 1802291, 1801010, 1798808]

theorem cells124_length : cells124.length = 650 := by native_decide

theorem cells124_sum : cells124.sum = 125 * 22735524 := by native_decide

/-- The subset-sum mask for the largest cell (index 0): `22 735 524 - 14 859 669` is not reached. -/
theorem cert124 : (reach (fun i : Fin 650 => cells124.getD i 0) (22735524 - cells124.getD 0 0)
    ((List.finRange 650).filter (· ≠ 0))).testBit (22735524 - cells124.getD 0 0) = false := by native_decide

/-- **No function of the shape cells is equidistributed mod 125 on `P_124`** (given the law `cells124`). -/
theorem forms124 :
    ¬ ∃ φ : Fin 650 → Fin 125, ∀ b, ∑ i ∈ univ.filter (fun i => φ i = b), cells124.getD i 0 = 22735524 :=
  no_grouping (fun i : Fin 650 => cells124.getD i 0) 22735524 0 fun _ => cert124

end Crank.K125.Cells
