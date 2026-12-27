use std::collections::BTreeMap;
use std::time::Instant;

fn prime_sieve(cap: usize) -> Vec<bool> {
    let mut prime = vec![true; cap + 1];
    prime[0] = false;
    prime[1] = false;
    for candidate in 2..=cap.isqrt() {
        if prime[candidate] {
            for x in (candidate*candidate..=cap).step_by(candidate) {
                prime[x] = false;
            }
        }
    }
    prime
}

fn divisor_sum(mut n: usize, primes: &[usize]) -> usize {
    let mut answer = 1;
    for &p in primes {
        if p > n / p { break; }
        if n % p != 0 { continue; }
        let mut power = 1;
        let mut subtotal = 1;
        while n % p == 0 {
            n /= p;
            power *= p;
            subtotal += power;
        }
        answer *= subtotal;
    }
    if n > 1 { answer *= 1 + n; }
    answer
}

fn gcd(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        (a,b) = (b,a%b);
    }
    a
}

fn main() {
    let bound: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    assert!((100..=200_000_000).contains(&bound));
    let start = Instant::now();
    let prime = prime_sieve(bound+3);
    let primes: Vec<_> = (2..=bound.isqrt()).filter(|&p| prime[p]).collect();
    for coefficient in [4,50] {
        let mut endpoints = 0;
        let mut bad = 0;
        let mut common_primes = BTreeMap::new();
        for root in 1..=(bound/coefficient).isqrt() {
            let k = coefficient * root * root;
            if k < 5 || !prime[k-3] || !prime[k+3] { continue; }
            if k > 10 {
                let residue = root % 7;
                assert!(if coefficient == 4 { residue != 1 && residue != 6 } else { residue != 2 && residue != 5 });
            }
            endpoints += 1;
            let g = gcd(k, divisor_sum(k, &primes));
            if prime[g] && g != 2 {
                bad += 1;
                *common_primes.entry(g).or_insert(0) += 1;
            }
        }
        println!("N={bound} coefficient={coefficient} endpoints={endpoints} exceptions={bad} gcd_histogram={common_primes:?}");
    }
    println!("elapsed_ms={}", start.elapsed().as_millis());
}
