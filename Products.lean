import Spec

/- Kernel check of all five MGF product bounds. This uses direct binomial
sums, integer square roots and integer upper rounding independently of
the Pascal recurrence in the generator. It only checks arithmetic.
See COVERAGE.md for the application to paths and the unbounded tail. -/
set_option autoImplicit false

namespace ParkPham

/-- In billionths, in the order of tails followed by xTail. -/
def productCaps : List Nat :=
  [26298257548, 9406649350, 28145395112, 17998718837, 7979966617]

namespace Products

def unit : Nat := 10 ^ 24
def up (a b : Nat) : Nat := (a + b - 1) / b

/-- The exact numerator of E(n,P/1000) over P^n. Start at t=n, C(n,n)=1
and descend through t=floor(n/2)+1. The next coefficient is C(n,t-1). -/
def numerator (P n : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | left + 1, c =>
    let t := n / 2 + left + 1
    c * 1000 ^ t * P ^ (n - t) + numerator P n left (c * t / (n + 1 - t))

/-- Losses in units of unit^(-2), rounded up. -/
def loss (P n : Nat) : Nat :=
  up (unit ^ 2 * numerator P n (n - n / 2) 1) (P ^ n)

/-- At level j, h = 2^(j-2). Start the geometric sum at h+1. -/
def envelope (P h : Nat) : Nat :=
  up (unit ^ 2 * 4000 ^ (h+1)) (2 * P ^ h * (P - 4000))

/-- Lower sum through degree 30 for exp(price * terminal / 10^6). -/
def taylor (z : Nat) : Nat → Nat → Nat
  | 0, term => term
  | left + 1, term =>
    term + taylor z left (term * z / (1000000 * (30 - left)))

/-- The MGF factor and products use the scale unit. Invalid factors
propagate a value above every cap through products and maxima. -/
def factor (theta r : Nat) : Nat :=
  if theta * r < 1000 * unit then
    up (unit * 1000 * (unit - r)) (1000 * unit - theta * r)
  else 1000 * unit

def multiply (a b : Nat) : Nat := up (a * b) unit

/-- At rank i the reversed list records prefix maxima at i-1,...,0.
The offset i-1-i/2 accesses the maximum over the whole legal child set. -/
def paths (op : Nat → Nat → Nat) : List Nat → List Nat → Nat
  | [], table => table.headD 0
  | x :: xs, table =>
    let i := table.length
    let child := table.getD (i - 1 - i / 2) 0
    let value := max (table.headD 0) (op x child)
    paths op xs (value :: table)

/-- W_i/unit >= sqrt(E_i), S is the largest sum of W_i on a path.
With budget (reserve/1000)*W_i/S, a valid rate is W_i*S*1000/(reserve*unit²). -/
def treeProduct (t : Tail) (f0 reserve : Nat) (es : List Nat) : Nat :=
  let ws := es.map fun e => e.sqrt + 1
  let s := paths Nat.add ws [0, 0]
  let fs := ws.map fun w => factor t.theta (up (1000 * w * s) (reserve * unit))
  paths multiply fs [f0, unit]

/-- For j=1..6 maximize over (2^(j-1),2^j]. For j=7,8 use the envelope. -/
def levelProduct (t : Tail) (f0 : Nat) (es : List Nat) : Nat :=
  (t.low.zipIdx 1).foldl (fun prod pair =>
    let j := pair.2
    let count := 2 ^ (j-1)
    let e := if j ≤ 6 then ((es.drop (count-1)).take count).foldl max 0
             else envelope t.price (2 ^ (j-2))
    multiply prod (factor t.theta (up (1000 * e) (pair.1 * unit)))) f0

/-- The first high retry bound r/unit uses half the high reserve.
The ratio test ensures geometric decay by at least one half. Thus
1/(1 - 2*theta*r/unit) bounds the remaining product. Compare against
the recorded billionths and the log cap. Require that lowering the
recorded numerator by one fails for this rational enclosure. -/
def check (t : Tail) (cap : Nat) : Bool :=
  let es := (List.range' 2 63).map (loss t.price)
  let r0 := up (unit ^ 2) (taylor (t.price * t.terminal) 30 unit)
  let f0 := factor t.theta r0
  let base := if t.k ≤ 8 then treeProduct t f0 (t.low.headD 0) es else levelProduct t f0 es
  let h := if t.k ≤ 8 then 32 else 128
  let r := up (2000 * envelope t.price h) (t.high * unit)
  decide (4000 < t.price) && decide (1000 < t.theta) &&
    decide (0 < t.high) && t.low.all (fun m => decide (0 < m)) &&
    decide (t.low.length = if t.k ≤ 8 then 1 else 8) &&
    decide (4 * 4000 ^ h ≤ t.price ^ h) &&
    decide (2 * t.theta * r < 1000 * unit) &&
    decide ((cap - 1) * (1000 * unit - 2 * t.theta * r) < 10^9 * 1000 * base) &&
    decide (10^9 * 1000 * base ≤ cap * (1000 * unit - 2 * t.theta * r)) &&
    decide (100 * cap ≤ 10^9 * t.cap)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem all_products :
    (tails ++ [xTail]).length = productCaps.length ∧
    ((tails ++ [xTail]).zip productCaps).all (fun z => check z.1 z.2) = true := by
  decide +kernel

end Products
end ParkPham
