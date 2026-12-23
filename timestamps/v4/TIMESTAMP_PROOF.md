# Cryptographic Timestamp Proof — paper_intron-bracket-paradox (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_intron-bracket-paradox (v4)`
- **Proof Package Generated:** `2026-12-23 02:49:19 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `fa0c3fdf8c41b78de0a5d574b5b6428d2678c10d1c56cf3857ede6af7e40028e`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:49:13 UTC** (signed by DigiCert, serial `0x50860B384F848B1D003ACD142648E516`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:49 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `intron_bracket_paradox_v4.pdf` | 800,007 | `e4e8f62a46cbe207a680914645af77d325501c8a24714d832629ee768acfbb97` |
| `intron_bracket_paradox_v4.tex` | 86,722 | `be425db4318e9c9beeba8350b8503f621446ec41cafc37276f6ba74cb396159d` |
| `intron_bracket_paradox_v4_source.zip` | 262,958 | `4ce3a95223a516026d04919fa402104b70dc80fb325750ed6b8ce8d0a76f7d0a` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `fa0c3fdf8c41b78de0a5d574b5b6428d2678c10d1c56cf3857ede6af7e40028e`) at **`2026-12-23 02:49:13 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `intron_bracket_paradox_v4.pdf.tsr` certifies `intron_bracket_paradox_v4.pdf` (SHA-256 `e4e8f62a46cbe207a680914645af77d325501c8a24714d832629ee768acfbb97`) at **`2026-12-23 02:49:13 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `fa0c3fdf8c41b78de0a5d574b5b6428d2678c10d1c56cf3857ede6af7e40028e`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `intron_bracket_paradox_v4.pdf.ots` certifies `intron_bracket_paradox_v4.pdf` (SHA-256 `e4e8f62a46cbe207a680914645af77d325501c8a24714d832629ee768acfbb97`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25549544
- **GitHub:** https://github.com/david44hello/paper_intron-bracket-paradox/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25549544`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_intron-bracket-paradox/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_intron-bracket-paradox`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `intron_bracket_paradox_v4.pdf` and `intron_bracket_paradox_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
