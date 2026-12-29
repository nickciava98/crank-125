import Pi.GCert
import Pi.GC.H99
import Pi.GC.P99_00
import Pi.GC.P99_01
import Pi.GC.P99_02
import Pi.GC.P99_03
import Pi.GC.P99_04
import Pi.GC.P99_05
import Pi.GC.P99_06
import Pi.GC.P99_07
import Pi.GC.P99_08
import Pi.GC.P99_09
import Pi.GC.P99_10
import Pi.GC.P99_11
import Pi.GC.P99_12
import Pi.GC.P99_13
import Pi.GC.P99_14
import Pi.GC.P99_15
import Pi.GC.P99_16
import Pi.GC.P99_17
import Pi.GC.P99_18
import Pi.GC.P99_19
import Pi.GC.P99_20
import Pi.GC.P99_21
import Pi.GC.P99_22
import Pi.GC.P99_23
import Pi.GC.P99_24
import Pi.GC.P99_25
import Pi.GC.P99_26
import Pi.GC.P99_27
import Pi.GC.P99_28
import Pi.GC.P99_29
import Pi.GC.P99_30
import Pi.GC.P99_31
import Pi.GC.P99_32
import Pi.GC.P99_33
import Pi.GC.P99_34
import Pi.GC.P99_35
import Pi.GC.P99_36
import Pi.GC.P99_37
import Pi.GC.P99_38
import Pi.GC.P99_39
import Pi.GC.P99_40
import Pi.GC.P99_41
import Pi.GC.P99_42
import Pi.GC.P99_43
import Pi.GC.P99_44
import Pi.GC.P99_45
import Pi.GC.P99_46
import Pi.GC.P99_47
import Pi.GC.P99_48
/-! # Theorem G at n = 99

For every `a ∈ (ℤ/125)⁴`, `b ∈ (ℤ/125)⁵` and every shift `k`, the statistic `a·c(λ) + b·|Q(λ)|` (5-core charges `c`,
5-quotient sizes `|Q_r|`) is not equidistributed modulo 125 on the partitions of 99. -/
namespace GT

open GF

theorem G99_final (v : Fin 9 → ZMod 125) (k : ZMod 125) :
    ¬ ∀ ρ : ZMod 125, 125 * Nat.card {μ : {μ : YoungDiagram // μ.card = 99} // gstat v μ.1 + k = ρ} =
      Fintype.card (Nat.Partition 99) :=
  G_of_cert 99 (by norm_num) 723 49 15 (by norm_num) ghead99 (by norm_num)
    (fun k hk => by
      interval_cases k
      exacts [gpart99_0, gpart99_1, gpart99_2, gpart99_3, gpart99_4, gpart99_5, gpart99_6, gpart99_7, gpart99_8, gpart99_9, gpart99_10, gpart99_11, gpart99_12, gpart99_13, gpart99_14, gpart99_15, gpart99_16, gpart99_17, gpart99_18, gpart99_19, gpart99_20, gpart99_21, gpart99_22, gpart99_23, gpart99_24, gpart99_25, gpart99_26, gpart99_27, gpart99_28, gpart99_29, gpart99_30, gpart99_31, gpart99_32, gpart99_33, gpart99_34, gpart99_35, gpart99_36, gpart99_37, gpart99_38, gpart99_39, gpart99_40, gpart99_41, gpart99_42, gpart99_43, gpart99_44, gpart99_45, gpart99_46, gpart99_47, gpart99_48]) v k

end GT
