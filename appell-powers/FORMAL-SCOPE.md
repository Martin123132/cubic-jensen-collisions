# Formal statement map

| Result | Main declaration |
| --- | --- |
| Coefficient/recurrence bridge and finite operator exponentials | `CubicAppell.exponential_eq`, `CubicAppell.Transfer.heat_operator`, `CubicAppell.Transfer.power_operator` |
| Actual entire solutions with prescribed initial values; duality | `CubicAppell.entire_pair`, `CubicAppell.cubic_double_iff` |
| At real heat, each multiple root is real and exactly double | `CubicAppell.real_and_double` |
| Unique extreme double root and simple heat discriminant event | `CubicAppell.real_event` |
| Local heat-time orientation and gap rate | `CubicAppell.Split.rightmost_split` |
| Distinct real heat counts and the strict-prefix identity | `CubicAppell.Census.heat_census`, `CubicAppell.Census.running` |
| Nonzero signed power-time counts; origin factor and real simplicity | `CubicAppell.Census.power_census`, `CubicAppell.Census.reduced_census`, `CubicAppell.Census.zero_lambda` |
| Fixed-disk power splitting, edge sign and complex square-gap limit | `CubicAppell.Transfer.power_split` |
| Direct time identity and double-contact coefficient | `CubicAppell.Transfer.power_pde`, `CubicAppell.Transfer.contact_slope` |

The heat census includes degrees zero and one. The power statements have positive degree, and the nonzero collision theorem assumes real lambda and nonzero real time. The signed census and reduced factor use nonzero lambda; the zero-lambda case has no nonzero event. No assertion is made about general complex-time squarefreeness. The formal exclusion uses a pointwise Hermite-polynomial argument, and the formal simplicity proof uses first-order algebra; the standalone paper also gives analytic arguments. The replay is not a formalization of every sentence in the paper.
