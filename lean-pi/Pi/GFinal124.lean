import Pi.GCert
import Pi.GC.H124
import Pi.GC.P124_00
import Pi.GC.P124_01
import Pi.GC.P124_02
import Pi.GC.P124_03
import Pi.GC.P124_04
import Pi.GC.P124_05
import Pi.GC.P124_06
import Pi.GC.P124_07
import Pi.GC.P124_08
import Pi.GC.P124_09
import Pi.GC.P124_10
import Pi.GC.P124_11
import Pi.GC.P124_12
import Pi.GC.P124_13
import Pi.GC.P124_14
import Pi.GC.P124_15
import Pi.GC.P124_16
import Pi.GC.P124_17
import Pi.GC.P124_18
import Pi.GC.P124_19
import Pi.GC.P124_20
import Pi.GC.P124_21
import Pi.GC.P124_22
import Pi.GC.P124_23
import Pi.GC.P124_24
import Pi.GC.P124_25
import Pi.GC.P124_26
import Pi.GC.P124_27
import Pi.GC.P124_28
import Pi.GC.P124_29
import Pi.GC.P124_30
import Pi.GC.P124_31
import Pi.GC.P124_32
import Pi.GC.P124_33
import Pi.GC.P124_34
import Pi.GC.P124_35
import Pi.GC.P124_36
import Pi.GC.P124_37
import Pi.GC.P124_38
import Pi.GC.P124_39
import Pi.GC.P124_40
import Pi.GC.P124_41
import Pi.GC.P124_42
import Pi.GC.P124_43
import Pi.GC.P124_44
import Pi.GC.P124_45
import Pi.GC.P124_46
import Pi.GC.P124_47
import Pi.GC.P124_48
/-! # Theorem G at n = 124

For every `a ∈ (ℤ/125)⁴`, `b ∈ (ℤ/125)⁵` and every shift `k`, the statistic `a·c(λ) + b·|Q(λ)|` (5-core charges `c`,
5-quotient sizes `|Q_r|`) is not equidistributed modulo 125 on the partitions of 124. -/
namespace GT

open GF

theorem G124_final (v : Fin 9 → ZMod 125) (k : ZMod 125) :
    ¬ ∀ ρ : ZMod 125, 125 * Nat.card {μ : {μ : YoungDiagram // μ.card = 124} // gstat v μ.1 + k = ρ} =
      Fintype.card (Nat.Partition 124) :=
  G_of_cert 124 (by norm_num) 723 49 15 (by norm_num) ghead124 (by norm_num)
    (fun k hk => by
      interval_cases k
      exacts [gpart124_0, gpart124_1, gpart124_2, gpart124_3, gpart124_4, gpart124_5, gpart124_6, gpart124_7, gpart124_8, gpart124_9, gpart124_10, gpart124_11, gpart124_12, gpart124_13, gpart124_14, gpart124_15, gpart124_16, gpart124_17, gpart124_18, gpart124_19, gpart124_20, gpart124_21, gpart124_22, gpart124_23, gpart124_24, gpart124_25, gpart124_26, gpart124_27, gpart124_28, gpart124_29, gpart124_30, gpart124_31, gpart124_32, gpart124_33, gpart124_34, gpart124_35, gpart124_36, gpart124_37, gpart124_38, gpart124_39, gpart124_40, gpart124_41, gpart124_42, gpart124_43, gpart124_44, gpart124_45, gpart124_46, gpart124_47, gpart124_48]) v k

end GT
