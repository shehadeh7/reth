use alloy_primitives::{Address, U256};
use std::error::Error;
use std::fs::File;
use std::io::{BufRead, BufReader};

pub type Transfer = (Address, Address, Address, U256);

pub fn load_preload_batches(
    csv_path: &str,
    preload_count: usize,
) -> Result<Vec<Vec<Transfer>>, Box<dyn Error>> {
    let file = File::open(csv_path)?;
    let reader = BufReader::new(file);

    let mut batches: Vec<Vec<Transfer>> = Vec::new();
    let mut previous_block: Option<u64> = None;

    for line in reader.lines().skip(1) {
        let line = line?;
        let line = line.trim();

        if line.is_empty() {
            continue;
        }

        let columns: Vec<&str> = line.split(',').collect();

        if columns.len() != 5 {
            return Err(format!("Invalid CSV row: {}", line).into());
        }

        let block_number: u64 = columns[0].parse()?;

        if previous_block != Some(block_number) {
            if let Some(previous) = previous_block {
                if block_number <= previous {
                    return Err("CSV blocks must be in ascending order".into());
                }
            }

            if batches.len() == preload_count {
                break;
            }

            batches.push(Vec::new());
            previous_block = Some(block_number);
        }

        let token: Address = columns[1].parse()?;
        let sender: Address = columns[2].parse()?;
        let recipient: Address = columns[3].parse()?;
        let amount = U256::from_str_radix(columns[4], 10)?;

        batches.last_mut().unwrap().push((
            token,
            sender,
            recipient,
            amount,
        ));
    }

    if batches.len() != preload_count {
        return Err(format!(
            "Expected {} batches, found {}",
            preload_count,
            batches.len()
        )
            .into());
    }

    Ok(batches)
}

#[test]
fn test_csv_preload() {
    let batches = load_preload_batches(
        "/home/shehs/working_dir/ronaldo_testing/Throughput_testing/aml_transfers.csv",
        1200,
    )
        .unwrap();

    assert_eq!(batches.len(), 1200);

    let total_transfers: usize =
        batches.iter().map(|batch| batch.len()).sum();

    println!("Loaded batches: {}", batches.len());
    println!("Total transfers: {}", total_transfers);
    println!("First batch transfers: {}", batches[0].len());
    println!("Last batch transfers: {}", batches[1199].len());
}
