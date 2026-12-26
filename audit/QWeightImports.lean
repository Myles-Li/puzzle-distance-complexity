-- SPDX-License-Identifier: MIT
-- 复用无素数版本的幂次展开。只需要稀疏线性和的初等算术。
import sparse.PowerDigits
import SizeCodec
namespace WeightProjection
open SharedLine CubeGap SizeGate
#print axioms WeightProjection.split_products
#print axioms WeightProjection.tail_le
end WeightProjection
