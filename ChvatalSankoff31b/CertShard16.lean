module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard16_c0 : checkRange mainTree 3527 27 = true := rfl
theorem shard16_c1 : checkRange mainTree 3554 28 = true := rfl
theorem shard16_c2 : checkRange mainTree 3582 27 = true := rfl
theorem shard16_c3 : checkRange mainTree 3609 28 = true := rfl
theorem shard16_c4 : checkRange mainTree 3637 27 = true := rfl
theorem shard16_c5 : checkRange mainTree 3664 28 = true := rfl
theorem shard16_c6 : checkRange mainTree 3692 27 = true := rfl
theorem shard16_c7 : checkRange mainTree 3719 28 = true := rfl

theorem shard16_ok : ∀ i, 3527 ≤ i → i < 3747 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 3554 then
    exact checkRange_sound shard16_c0 i (by omega) (by omega)
  else
  if h1 : i < 3582 then
    exact checkRange_sound shard16_c1 i (by omega) (by omega)
  else
  if h2 : i < 3609 then
    exact checkRange_sound shard16_c2 i (by omega) (by omega)
  else
  if h3 : i < 3637 then
    exact checkRange_sound shard16_c3 i (by omega) (by omega)
  else
  if h4 : i < 3664 then
    exact checkRange_sound shard16_c4 i (by omega) (by omega)
  else
  if h5 : i < 3692 then
    exact checkRange_sound shard16_c5 i (by omega) (by omega)
  else
  if h6 : i < 3719 then
    exact checkRange_sound shard16_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard16_c7 i (by omega) (by omega)

end ChvatalSankoff31b
