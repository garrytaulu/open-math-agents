import Growth
namespace ToothpickGrowth
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
theorem stage3 : added 3 = 16 := by decide +kernel
theorem stage5 : added 5 = 16 := by decide +kernel
theorem stage9 : added 9 = 16 := by decide +kernel
theorem stage17 : added 17 = 16 := by decide +kernel
#print axioms stage3
#print axioms stage5
#print axioms stage9
#print axioms stage17
end ToothpickGrowth
