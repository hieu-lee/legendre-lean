import Legendre.P2.Smooth.Discharge.LinearPointwise
import Legendre.P2.Smooth.Discharge.Ray55Adapter
import Legendre.P2.Smooth.Discharge.RayCertificates

namespace Legendre.P2.Smooth.Ray55

theorem linearGreaves55 : LinearGreavesInputs :=
  Ray.linearGreaves_of_checks sharedRay_certificate
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Legendre.P2.Smooth.Ray55

namespace Legendre.P2.Smooth.Ray70

theorem linearGreaves70 : ray.LinearGreavesInputs :=
  Ray.linearGreaves_of_checks checkedRayCertificate
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Legendre.P2.Smooth.Ray70

namespace Legendre.P2.Smooth.Ray95

theorem linearGreaves95 : ray.LinearGreavesInputs :=
  Ray.linearGreaves_of_checks checkedRayCertificate
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Legendre.P2.Smooth.Ray95

namespace Legendre.P2.Smooth.Ray135

theorem linearGreaves135 : ray.LinearGreavesInputs :=
  Ray.linearGreaves_of_checks checkedRayCertificate
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Legendre.P2.Smooth.Ray135
