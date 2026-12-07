import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16384 in
noncomputable def batch05Witnesses : Array Witness :=
  orderBatchData% (include_str "../../../Tasks/B02-05.json")

def batch05 : Prop := BatchSpec batch05Witnesses 124 725

end FivePointMonotone.OrderCertificate
