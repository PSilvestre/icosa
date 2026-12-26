//! Exact integers. A value that fits `i64` is stored inline and computes with
//! checked machine arithmetic. Only a value outside `i64` uses a heap integer.
use num_bigint::{BigInt, ParseBigIntError, Sign};
use num_integer::Integer;
use num_traits::{Num, One, Signed, ToPrimitive, Zero};
use std::{
    cmp::Ordering,
    fmt,
    iter::{Product, Sum},
    ops::{
        Add, AddAssign, Div, DivAssign, Mul, MulAssign, Neg, Rem, RemAssign, Shl, Shr, Sub,
        SubAssign,
    },
    str::FromStr,
};

/// An exact integer. Equal values have one representation, so the derived
/// equality and hash are equality and hash of the value.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Int(Repr);

#[derive(Clone, PartialEq, Eq, Hash)]
enum Repr {
    Small(i64),
    /// A value outside `i64`.
    Big(Box<BigInt>),
}

/// The value is outside the range of the target type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OutOfRange;

impl fmt::Display for OutOfRange {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("integer out of range")
    }
}

impl std::error::Error for OutOfRange {}

impl Int {
    pub const ZERO: Int = Int(Repr::Small(0));
    pub const ONE: Int = Int(Repr::Small(1));

    /// Accumulate an exact product without materialising a temporary integer on the inline path.
    #[inline]
    pub(crate) fn add_product(&mut self, a: &Self, b: &Self) {
        if let (Repr::Small(x), Repr::Small(y), Repr::Small(z)) = (&mut self.0, &a.0, &b.0)
            && let Some(sum) = y.checked_mul(*z).and_then(|p| x.checked_add(p))
        {
            *x = sum;
            return;
        }
        *self += a * b;
    }

    /// The number of bits of the magnitude. Zero has none.
    pub fn bits(&self) -> u64 {
        match &self.0 {
            Repr::Small(0) => 0,
            Repr::Small(v) => u64::from(v.unsigned_abs().ilog2() + 1),
            Repr::Big(v) => v.bits(),
        }
    }

    pub fn sign(&self) -> Sign {
        match &self.0 {
            Repr::Small(v) => match v.cmp(&0) {
                Ordering::Less => Sign::Minus,
                Ordering::Equal => Sign::NoSign,
                Ordering::Greater => Sign::Plus,
            },
            Repr::Big(v) => v.sign(),
        }
    }

    #[must_use]
    pub fn pow(&self, exponent: u32) -> Int {
        if let Repr::Small(v) = self.0
            && let Some(power) = v.checked_pow(exponent)
        {
            return Int(Repr::Small(power));
        }
        Int::from(self.wide().pow(exponent))
    }

    pub fn to_bigint(&self) -> BigInt {
        self.wide().into_owned()
    }

    fn wide(&self) -> std::borrow::Cow<'_, BigInt> {
        match &self.0 {
            Repr::Small(v) => std::borrow::Cow::Owned(BigInt::from(*v)),
            Repr::Big(v) => std::borrow::Cow::Borrowed(v),
        }
    }
}

impl From<BigInt> for Int {
    fn from(value: BigInt) -> Int {
        match i64::try_from(&value) {
            Ok(v) => Int(Repr::Small(v)),
            Err(_) => Int(Repr::Big(Box::new(value))),
        }
    }
}

// Use the machine result when both operands are small and it does not overflow.
#[inline]
fn binary<T>(
    a: &Int,
    b: &Int,
    small: impl FnOnce(i64, i64) -> Option<T>,
    big: impl FnOnce(&BigInt, &BigInt) -> T,
) -> T {
    if let (Repr::Small(x), Repr::Small(y)) = (&a.0, &b.0)
        && let Some(v) = small(*x, *y)
    {
        return v;
    }
    big(&a.wide(), &b.wide())
}

#[inline]
fn arithmetic(
    a: &Int,
    b: &Int,
    small: impl FnOnce(i64, i64) -> Option<i64>,
    big: impl FnOnce(&BigInt, &BigInt) -> BigInt,
) -> Int {
    binary(a, b, |x, y| small(x, y).map(|v| Int(Repr::Small(v))), |x, y| Int::from(big(x, y)))
}

/// The right operand of an operator: an integer by value or by reference, or a machine
/// integer. Unlike `Into<Int>` it never copies a borrowed heap integer.
pub trait Operand {
    fn with<T>(self, operation: impl FnOnce(&Int) -> T) -> T;
}

impl Operand for Int {
    #[inline]
    fn with<T>(self, operation: impl FnOnce(&Int) -> T) -> T {
        operation(&self)
    }
}

impl Operand for &Int {
    #[inline]
    fn with<T>(self, operation: impl FnOnce(&Int) -> T) -> T {
        operation(self)
    }
}

macro_rules! operators {
    ($($Op:ident $op:ident $Assign:ident $assign:ident $checked:ident $sym:tt;)*) => {$(
        impl<R: Operand> $Op<R> for &Int {
            type Output = Int;
            #[inline]
            fn $op(self, rhs: R) -> Int {
                rhs.with(|rhs| arithmetic(self, rhs, i64::$checked, |a, b| a $sym b))
            }
        }
        impl<R: Operand> $Op<R> for Int {
            type Output = Int;
            #[inline]
            fn $op(self, rhs: R) -> Int {
                &self $sym rhs
            }
        }
        impl<R: Operand> $Assign<R> for Int {
            #[inline]
            fn $assign(&mut self, rhs: R) {
                *self = &*self $sym rhs;
            }
        }
        machine_operators!($Op $op $sym; i8 i16 i32 i64 i128 isize u8 u16 u32 u64 u128 usize);
    )*};
}

macro_rules! machine_operators {
    ($Op:ident $op:ident $sym:tt; $($t:ty)*) => {$(
        impl $Op<&Int> for $t {
            type Output = Int;
            #[inline]
            fn $op(self, rhs: &Int) -> Int {
                Int::from(self) $sym rhs
            }
        }
        impl $Op<Int> for $t {
            type Output = Int;
            #[inline]
            fn $op(self, rhs: Int) -> Int {
                Int::from(self) $sym rhs
            }
        }
    )*};
}

operators! {
    Add add AddAssign add_assign checked_add +;
    Sub sub SubAssign sub_assign checked_sub -;
    Mul mul MulAssign mul_assign checked_mul *;
    Div div DivAssign div_assign checked_div /;
    Rem rem RemAssign rem_assign checked_rem %;
}

macro_rules! conversions {
    ($($t:ty)*) => {$(
        impl From<$t> for Int {
            #[inline]
            fn from(value: $t) -> Int {
                match i64::try_from(value) {
                    Ok(v) => Int(Repr::Small(v)),
                    Err(_) => Int::from(BigInt::from(value)),
                }
            }
        }
        impl Operand for $t {
            #[inline]
            fn with<T>(self, operation: impl FnOnce(&Int) -> T) -> T {
                operation(&Int::from(self))
            }
        }
        impl TryFrom<&Int> for $t {
            type Error = OutOfRange;
            #[inline]
            fn try_from(value: &Int) -> Result<$t, OutOfRange> {
                match &value.0 {
                    Repr::Small(v) => <$t>::try_from(*v).map_err(|_| OutOfRange),
                    Repr::Big(v) => <$t>::try_from(&**v).map_err(|_| OutOfRange),
                }
            }
        }
        impl TryFrom<Int> for $t {
            type Error = OutOfRange;
            #[inline]
            fn try_from(value: Int) -> Result<$t, OutOfRange> {
                <$t>::try_from(&value)
            }
        }
    )*};
}

conversions!(i8 i16 i32 i64 i128 isize u8 u16 u32 u64 u128 usize);

impl From<bool> for Int {
    fn from(value: bool) -> Int {
        Int::from(i64::from(value))
    }
}

impl Neg for &Int {
    type Output = Int;
    #[inline]
    fn neg(self) -> Int {
        Int::ZERO - self
    }
}

impl Neg for Int {
    type Output = Int;
    #[inline]
    fn neg(self) -> Int {
        -&self
    }
}

impl Shl<usize> for &Int {
    type Output = Int;
    fn shl(self, shift: usize) -> Int {
        Int::from(&*self.wide() << shift)
    }
}

impl Shl<usize> for Int {
    type Output = Int;
    fn shl(self, shift: usize) -> Int {
        &self << shift
    }
}

/// Division by a power of two that rounds toward negative infinity.
impl Shr<usize> for &Int {
    type Output = Int;
    fn shr(self, shift: usize) -> Int {
        match &self.0 {
            Repr::Small(v) => Int::from(v >> shift.min(63)),
            Repr::Big(v) => Int::from(&**v >> shift),
        }
    }
}

impl Shr<usize> for Int {
    type Output = Int;
    fn shr(self, shift: usize) -> Int {
        &self >> shift
    }
}

impl Ord for Int {
    fn cmp(&self, other: &Self) -> Ordering {
        // A large value is above or below every small value by its sign.
        let side =
            |v: &BigInt| if v.sign() == Sign::Plus { Ordering::Greater } else { Ordering::Less };
        match (&self.0, &other.0) {
            (Repr::Small(a), Repr::Small(b)) => a.cmp(b),
            (Repr::Big(a), Repr::Big(b)) => a.cmp(b),
            (Repr::Big(a), Repr::Small(_)) => side(a),
            (Repr::Small(_), Repr::Big(b)) => side(b).reverse(),
        }
    }
}

impl PartialOrd for Int {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Default for Int {
    fn default() -> Int {
        Int::ZERO
    }
}

impl fmt::Display for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            Repr::Small(v) => fmt::Display::fmt(v, f),
            Repr::Big(v) => fmt::Display::fmt(v, f),
        }
    }
}

impl fmt::Debug for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl FromStr for Int {
    type Err = ParseBigIntError;
    fn from_str(text: &str) -> Result<Int, ParseBigIntError> {
        text.parse::<i64>().map(Int::from).or_else(|_| Int::from_str_radix(text, 10))
    }
}

impl serde::Serialize for Int {
    fn serialize<S: serde::Serializer>(&self, out: S) -> std::result::Result<S::Ok, S::Error> {
        out.collect_str(self)
    }
}

impl<'de> serde::Deserialize<'de> for Int {
    fn deserialize<D: serde::Deserializer<'de>>(input: D) -> std::result::Result<Self, D::Error> {
        let text = <String as serde::Deserialize>::deserialize(input)?;
        text.parse().map_err(serde::de::Error::custom)
    }
}

impl<R: Operand> Sum<R> for Int {
    fn sum<I: Iterator<Item = R>>(iter: I) -> Int {
        iter.fold(Int::ZERO, |sum, x| sum + x)
    }
}

impl<R: Operand> Product<R> for Int {
    fn product<I: Iterator<Item = R>>(iter: I) -> Int {
        iter.fold(Int::ONE, |product, x| product * x)
    }
}

impl Zero for Int {
    fn zero() -> Int {
        Int::ZERO
    }
    fn is_zero(&self) -> bool {
        matches!(self.0, Repr::Small(0))
    }
}

impl One for Int {
    fn one() -> Int {
        Int::ONE
    }
    fn is_one(&self) -> bool {
        matches!(self.0, Repr::Small(1))
    }
}

impl Num for Int {
    type FromStrRadixErr = ParseBigIntError;
    fn from_str_radix(text: &str, radix: u32) -> Result<Int, ParseBigIntError> {
        // `BigInt` skips an underscore between digits but rejects a leading one.
        let text = if text.contains('_') { "_" } else { text };
        BigInt::from_str_radix(text, radix).map(Int::from)
    }
}

impl Signed for Int {
    fn abs(&self) -> Int {
        if self.is_negative() { -self } else { self.clone() }
    }
    fn abs_sub(&self, other: &Int) -> Int {
        if self <= other { Int::ZERO } else { self - other }
    }
    fn signum(&self) -> Int {
        match self.sign() {
            Sign::Minus => Int(Repr::Small(-1)),
            Sign::NoSign => Int::ZERO,
            Sign::Plus => Int::ONE,
        }
    }
    fn is_positive(&self) -> bool {
        self.sign() == Sign::Plus
    }
    fn is_negative(&self) -> bool {
        self.sign() == Sign::Minus
    }
}

// The small paths exclude a zero divisor, `i64::MIN / -1` and gcd operands
// equal to `i64::MIN`, so no small result can overflow.
#[inline]
fn division<T>(divide: impl FnOnce(&i64, &i64) -> T) -> impl FnOnce(i64, i64) -> Option<T> {
    move |a, b| a.checked_div(b).map(|_| divide(&a, &b))
}

#[inline]
fn small_gcd(a: i64, b: i64) -> Option<i64> {
    (a != i64::MIN && b != i64::MIN).then(|| Integer::gcd(&a, &b))
}

#[inline]
fn pair<T: Into<Int>>((quotient, remainder): (T, T)) -> (Int, Int) {
    (quotient.into(), remainder.into())
}

impl Integer for Int {
    fn div_floor(&self, other: &Int) -> Int {
        arithmetic(self, other, division(Integer::div_floor), Integer::div_floor)
    }
    fn mod_floor(&self, other: &Int) -> Int {
        arithmetic(self, other, division(Integer::mod_floor), Integer::mod_floor)
    }
    fn div_ceil(&self, other: &Int) -> Int {
        arithmetic(self, other, division(Integer::div_ceil), Integer::div_ceil)
    }
    fn div_mod_floor(&self, other: &Int) -> (Int, Int) {
        let small = division(|a, b| pair(Integer::div_mod_floor(a, b)));
        binary(self, other, small, |a, b| pair(Integer::div_mod_floor(a, b)))
    }
    fn div_rem(&self, other: &Int) -> (Int, Int) {
        let small = division(|a, b| pair(Integer::div_rem(a, b)));
        binary(self, other, small, |a, b| pair(Integer::div_rem(a, b)))
    }
    fn gcd(&self, other: &Int) -> Int {
        arithmetic(self, other, small_gcd, Integer::gcd)
    }
    fn lcm(&self, other: &Int) -> Int {
        let small = |a: i64, b: i64| {
            if a == 0 || b == 0 {
                return Some(0);
            }
            (a / small_gcd(a, b)?).checked_mul(b)?.checked_abs()
        };
        arithmetic(self, other, small, Integer::lcm)
    }
    fn is_multiple_of(&self, other: &Int) -> bool {
        let small = |a: i64, b: i64| Some(if b == 0 { a == 0 } else { a.wrapping_rem(b) == 0 });
        binary(self, other, small, Integer::is_multiple_of)
    }
    fn is_even(&self) -> bool {
        match &self.0 {
            Repr::Small(v) => v & 1 == 0,
            Repr::Big(v) => v.is_even(),
        }
    }
    fn is_odd(&self) -> bool {
        !self.is_even()
    }
}

impl ToPrimitive for Int {
    fn to_i64(&self) -> Option<i64> {
        i64::try_from(self).ok()
    }
    fn to_u64(&self) -> Option<u64> {
        u64::try_from(self).ok()
    }
    fn to_i128(&self) -> Option<i128> {
        i128::try_from(self).ok()
    }
    fn to_u128(&self) -> Option<u128> {
        u128::try_from(self).ok()
    }
    fn to_f64(&self) -> Option<f64> {
        match &self.0 {
            Repr::Small(v) => v.to_f64(),
            Repr::Big(v) => v.to_f64(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Int, Repr};
    use num_integer::Integer;
    use num_traits::Signed;

    #[test]
    fn values_outside_i64_return_to_the_inline_form() {
        let max = Int::from(i64::MAX);
        let wide: Int = &max + 1;
        assert!(matches!(wide.0, Repr::Big(_)));
        assert_eq!(&wide - 1, max);
        assert!(matches!((&wide - Int::ONE).0, Repr::Small(_)));
        assert_eq!(-Int::from(i64::MIN), wide);
        assert_eq!(Int::from(i64::MIN) / -1, wide);
        assert!(Int::from(i64::MIN) < Int::ZERO && wide > max);
        assert_eq!(Int::from(i64::MIN).gcd(&Int::ZERO), wide);
    }

    #[test]
    fn signed_rounding_and_magnitudes() {
        assert_eq!(Int::from(-7).div_floor(&Int::from(2)), Int::from(-4));
        assert_eq!(Int::from(-7).mod_floor(&Int::from(2)), Int::ONE);
        assert_eq!(Int::from(i64::MIN).abs().bits(), 64);
        assert_eq!("-9223372036854775809".parse::<Int>().unwrap(), Int::from(i64::MIN) - 1);
        assert_eq!(&Int::from(-5) >> 1, Int::from(-3));
    }
}
