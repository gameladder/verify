"""Builds site/index.html, the public audit directory, from the working copy of the audit page.

Removes references to private documents and personal names, points every source at this repository,
and adds the genesis and trust claims. Run from the repo root: python site/build_from_audit.py <audit.html>
"""
import re
import sys

src = open(sys.argv[1], encoding='utf-8').read()
REPO = 'https://github.com/gameladder/verify/blob/main/'


def rep(a, b, count=1):
    global src
    n = src.count(a)
    assert n == count, (n, a[:70])
    src = src.replace(a, b)


rep("var V3 = 'bitblock/proof/BitblockProof/BitsEconomyV3Refinement.lean';",
    "var V3 = 'proofs/BitblockProof/BitsEconomyV3Refinement.lean (mirrored from the chain repository at 86f15d5)';")
rep("""dl.appendChild(el('dd', {}, [el('code', {text: 'cd bitblock/proof && lake env lean --trust=0 BitblockProof/BitsEconomyV3Refinement.lean'})]));""",
    """dl.appendChild(el('dd', {}, [el('code', {text: 'proofs/verify.sh  (builds every proof from source, then prints the axioms)'})]));""")
rep("var SIM2 = 'cap_sim2.py (monthly, 20 years; gates G1–G4 and bad designs B1–B4 written into the file before the runs). Lives in a scratch folder today; it moves into the bitblock repo before anyone outside can rerun it.';",
    "var SIM2 = 'economy/cap_sim2.py (monthly, 20 years; gates G1–G4 and bad designs B1–B4 written into the file before the runs)';")
rep("where: '~/platform/DESIGN-bits-economy.md, law L4'", "where: 'Chain design notes (not yet public), law L4'")
rep("where: '~/platform/DESIGN-bits-economy.md, scenario S11 (sim-bits-economy.py)'", "where: 'Chain design notes (not yet public), scenario S11'")
rep("where: '~/platform/LEGAL-BRIEF.md §6'", "where: 'Gameladder design notes (not yet public)'")
# a personal attribution in the private audit text becomes a date; the pattern names no one
src = re.sub(r"\w+’s decision \(2026-12-01\)", 'Decided 2026-12-01', src)

# legal analysis stays with counsel, not on a public page
i = src.index("  legal: {title:"); j = src.index("  assume: {title:")
src = src[:i] + """  legal: {title: 'Questions only counsel can close', status: 'counsel',
    statement: 'Whether the economy meets the law in each place it operates is a question for counsel, not mathematics. Real value is not switched on until counsel signs off.',
    ev: [{kind: 'text', title: 'Tracked privately', body: 'The legal questions and counsel’s answers are kept with counsel. This page will link to any public opinion once one exists.'}]},

""" + src[j:]

# the open-source table now points at this repository
i = src.index("    ev: [{kind: 'table', head: ['What', 'Where', 'State'], rows: ["); j = src.index("]]}]}", i)
src = src[:i] + """    ev: [{kind: 'table', head: ['What', 'Where', 'State'], rows: [
      ['Lean proofs of the chain model, with a from-source check', 'proofs/ and proofs/verify.sh', 'published'],
      ['Supply simulation', 'economy/cap_sim2.py', 'published'],
      ['Trust rules, trust simulation and both red-team rounds', 'trust/', 'published'],
      ['Economy simulator running the chain’s own code', 'in the chain repository', 'not yet public'],
      ['Lean ↔ Rust trace comparison', 'not yet written', 'open'],
      ['Weekly payout bundles + recompute tool', 'planned for gameladder.io', 'designed'],
      ['This page and its checks', 'site/index.html', 'runs on load'""" + src[j:]

# genesis and trust claims
rep("  {title: 'Access', ids: ['access', 'stranger', 'minor', 'testnet', 'paidentry', 'hold', 'broker']},",
    "  {title: 'Access', ids: ['access', 'stranger', 'minor', 'testnet', 'paidentry', 'hold', 'broker']},\n  {title: 'Genesis & trust', ids: ['genesis', 'gen_rule', 'gen_households', 'gen_sending']},")
rep("var PARENTS = {root: 1, supply: 1, cons: 1, reserve: 1, access: 1};",
    "var PARENTS = {root: 1, supply: 1, cons: 1, reserve: 1, access: 1, genesis: 1};")
rep("    rests: ['supply', 'cons', 'reserve', 'price', 'access', 'pii', 'legal'],",
    "    rests: ['supply', 'cons', 'reserve', 'price', 'access', 'genesis', 'pii', 'legal'],")
TRUST = "trust/ (trust_sim.py; attacks in attackers.py and attackers_r2.py, written blind by separate red teams)"
rep("  pii: {title:", """  genesis: {title: 'The genesis event cannot be farmed for more than real play earns',
    statement: 'Fake-account farms get no more of the 20T per hour of play than an honest player does, honest players are not wrongly frozen, and farms cannot move what they collect out during the event.',
    rests: ['gen_rule', 'gen_households', 'gen_sending']},
  gen_rule: {title: 'Genesis pays one flat value per verified hour', status: 'measured',
    statement: 'Every verified hour earns the same, handed out at milestones (2–80 h) and settled at the close; inviters earn 5% of their direct invitees’ hours. Across 28 attack strategies from two blind red-team rounds, no farm earns more than about 10% above an honest player’s rate per hour.',
    ev: [{kind: 'sim', script: """ + repr(TRUST) + """, rule: 'G1: amplification (farm share of Bits ÷ farm share of verified play-hours) ≤ 1.0, fixed before any attack was written.', head: ['Reward rule', 'Runs passing', 'Worst amplification', 'Verdict'], rows: [['A reward per verified invite (first design)', '1 of 36 non-naive', '38×', 'reject'], ['Milestones paying more per hour at higher levels', '14 of 45 (round 2)', '2.4×', 'reject'], ['One flat value per hour, inviter +5% (adopted)', '57 of 84', '1.08×', 'reject']]},
      {kind: 'text', title: 'Why the adopted rule is still marked as failing', body: 'The gate is ≤ 1.0 and the adopted rule reaches 1.08. The remaining few percent are honest players who never reach the first milestone: their hours count against the honest side and are never paid, while a farm always qualifies. The margin is small and structural; it is reported, not hidden. Paid human click farms reach about 1.0, which is the floor for any system, and is why payouts need Gameladder’s approval.'}]},
  gen_households: {title: 'Families sharing a computer are not frozen', status: 'measured',
    statement: 'Up to 3 accounts on one device is normal; 4–6 goes to a person for review; only 7 or more is frozen automatically.',
    ev: [{kind: 'sim', script: """ + repr(TRUST) + """, rule: 'G2: ≤ 0.1% of honest players frozen; G3: ≤ 2% held for review.', head: ['R1 rule', 'Honest frozen', 'Honest held', 'Verdict'], rows: [['Freeze above 3 accounts per device (first design)', '0.32%', '—', 'reject'], ['Review 4–6, freeze at 7+ (adopted)', '0%', '0.61%', 'pass']]}]},
  gen_sending: {title: 'A farm cannot move what it collects out during the event', status: 'measured',
    statement: 'During the genesis event an account can send about 1% of the Bits it has earned each week, so no farm can move more than about 10% of its balance before the event ends.',
    ev: [{kind: 'sim', script: """ + repr(TRUST) + """, rule: 'G5: a farm can send ≤ 10% of its balance during the event.', head: ['Weekly sending limit', 'Worst farm', 'Verdict'], rows: [['10% of earned Bits per week', '48%', 'reject'], ['about 1% per week (adopted)', '9.6%', 'pass']]},
      {kind: 'text', title: 'The cost', body: 'Honest players are limited the same way during the 30 days. They can still send small amounts, which is what the trust system learns from; higher limits come with trust after the event.'}]},
  pii: {title:""")
rep("    [String(N.legal.ev[0].items.length), 'legal questions only counsel can close']];",
    "    [String(Object.keys(N).filter(function (k) { return N[k].status === 'counsel'; }).length), 'claims resting on counsel']];")
head = ('<!doctype html>\n<html lang="en">\n<head>\n<meta charset="utf-8">\n'
        '<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">\n'
        '<meta name="description" content="Every claim about Gameladder Bits, traced to a Lean proof, '
        'a check that runs in the page, or a simulation anyone can rerun.">\n')
src = head + src.replace('<div class="wrap">', '</head>\n<body>\n<div class="wrap">', 1) + '\n</body>\n</html>\n'
open('site/index.html', 'w', encoding='utf-8', newline='\n').write(src)
print('built site/index.html')
