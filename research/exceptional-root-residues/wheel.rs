use std::collections::BTreeMap;

const PRIMES: [u64; 8] = [3, 5, 7, 11, 13, 17, 19, 23];

fn admissible(coefficient: u64, root: u64, prime: u64) -> bool {
    let midpoint = (coefficient % prime) * (root % prime).pow(2) % prime;
    let gap = 3 % prime;
    midpoint != gap && (midpoint + gap) % prime != 0
}

fn main() {
    for coefficient in [4, 50] {
        let mut modulus = 1;
        let mut classes = 1;
        let mut forbidden_counts = BTreeMap::new();
        for prime in PRIMES {
            let allowed = (0..prime).filter(|&r| admissible(coefficient, r, prime)).count();
            modulus *= prime;
            classes *= allowed as u64;
            forbidden_counts.insert(prime, prime - allowed as u64);
        }
        println!("k={coefficient}*u^2 modulus={modulus} surviving_classes={classes} forbidden_counts={forbidden_counts:?}");
    }
}
