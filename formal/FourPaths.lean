-- SPDX-License-Identifier: MIT
-- 按导读的顺序检查两张输入与两张混合盘。列出每步结束时空格的真实坐标。
import FourCheck
namespace GuideFour
set_option maxHeartbeats 9000000
set_option maxRecDepth 8000

-- LLURDRULURDD
theorem first : Exact (table 152746380) (2,2) 12 :=
  both [(2,1),(2,0),(1,0),(1,1),(2,1),(2,2),
        (1,2),(1,1),(0,1),(0,2),(1,2),(2,2)] (by decide) (by decide)

-- UULLDRRULDDR
theorem second : Exact (table 362148750) (2,2) 12 :=
  both [(1,2),(0,2),(0,1),(0,0),(1,0),(1,1),
        (1,2),(0,2),(0,1),(1,1),(2,1),(2,2)] (by decide) (by decide)

-- UULLDRRULDRD
theorem mixed : Exact (table 352146780) (2,2) 12 :=
  both [(1,2),(0,2),(0,1),(0,0),(1,0),(1,1),
        (1,2),(0,2),(0,1),(1,1),(1,2),(2,2)] (by decide) (by decide)

-- LLURDRULURDLDR
theorem last : Exact (table 162748350) (2,2) 14 :=
  both [(2,1),(2,0),(1,0),(1,1),(2,1),(2,2),
        (1,2),(1,1),(0,1),(0,2),(1,2),(1,1),(2,1),(2,2)] (by decide) (by decide)

#print axioms first
#print axioms second
#print axioms mixed
#print axioms last
end GuideFour
