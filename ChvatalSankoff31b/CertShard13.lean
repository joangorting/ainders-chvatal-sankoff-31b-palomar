module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard13_c0 : checkRange mainTree 2865 27 = true := rfl
theorem shard13_c1 : checkRange mainTree 2892 28 = true := rfl
theorem shard13_c2 : checkRange mainTree 2920 27 = true := rfl
theorem shard13_c3 : checkRange mainTree 2947 28 = true := rfl
theorem shard13_c4 : checkRange mainTree 2975 28 = true := rfl
theorem shard13_c5 : checkRange mainTree 3003 27 = true := rfl
theorem shard13_c6 : checkRange mainTree 3030 28 = true := rfl
theorem shard13_c7 : checkRange mainTree 3058 28 = true := rfl

theorem shard13_ok : ∀ i, 2865 ≤ i → i < 3086 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 2892 then
    exact checkRange_sound shard13_c0 i (by omega) (by omega)
  else
  if h1 : i < 2920 then
    exact checkRange_sound shard13_c1 i (by omega) (by omega)
  else
  if h2 : i < 2947 then
    exact checkRange_sound shard13_c2 i (by omega) (by omega)
  else
  if h3 : i < 2975 then
    exact checkRange_sound shard13_c3 i (by omega) (by omega)
  else
  if h4 : i < 3003 then
    exact checkRange_sound shard13_c4 i (by omega) (by omega)
  else
  if h5 : i < 3030 then
    exact checkRange_sound shard13_c5 i (by omega) (by omega)
  else
  if h6 : i < 3058 then
    exact checkRange_sound shard13_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard13_c7 i (by omega) (by omega)

end ChvatalSankoff31b
