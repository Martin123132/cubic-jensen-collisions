import OpSum
import PowerSeriesID

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Transfer
open Polynomial Filter Topology Census

theorem heat_operator (m : ℕ) (q : ℂ) :
    expD q (1/12) (X^m) = P q m := by
  rw [expD_eq,show (3:ℂ)*(1/12) = 1/4 by norm_num,at_quarter]

theorem power_operator (m : ℕ) (l t : ℂ) :
    expD (-t/(2*m)) (-t*l/(3*m^2)) (X^m) = power m l t := by
  rw [expD_eq,power,show 3*(-t*l/(3*(m:ℂ)^2)) = -t*l/m^2 by ring]

theorem heat_eval (m : ℕ) (q z : ℂ) :
    (expD q (1/12) (X^m)).eval z = cubic q m z := by
  rw [heat_operator,cubic_as_eval]

open PowerSeries in
theorem power_eval (m : ℕ) (l t z : ℂ) :
    (expD (-t/(2*m)) (-t*l/(3*m^2)) (Polynomial.X^m)).eval z =
    (m.factorial : ℂ) * PowerSeries.coeff m ((PowerSeries.exp ℂ).subst
      (PowerSeries.C z * PowerSeries.X + PowerSeries.C (-t/(2*m)) * PowerSeries.X^2 +
       PowerSeries.C (-t*l/(3*m^2))*PowerSeries.X^3)) := by
  rw [power_operator,Gen.power_coeff]

#check heat_operator
#check power_operator
#check power_eval

#print axioms heat_operator
#print axioms power_operator
#print axioms heat_eval
#print axioms power_eval
end CubicAppell.Transfer
