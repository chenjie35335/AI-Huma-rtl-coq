From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutLdEnable HumaDutPriority.
Import LdEnable.
From Huma Require Import HumaDutLdTrace HumaDutCommit HumaDutCsrEvent HumaDutLoadHistory
  HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadAddress HumaDutNpcFetch.
Import LoadLogic.
From Huma Require Import HumaDutReadTree HumaDutReadRoute HumaDutReadZero.
From Huma Require Import HumaDutPc. Import PhysicalPc.
From Huma Require Import HumaDutLdClass HumaDutResultRd.
From Huma Require Import HumaDutRobWrite HumaDutRobMask HumaDutWritePath HumaDutChecker
 HumaDutFetchLine HumaDutRobFlags HumaDutResultPath.
From Huma Require Import HumaDutSlotsBank0 HumaDutCapture0.
From Huma Require Import HumaDutNoWrite HumaDutResult HumaDutResultCommon HumaDutResultGraph
  HumaDutLdStep HumaDutWbBase HumaDutPrf.
Import NoWrite.
From Huma Require Import HumaDutRdDecode HumaDutRdPlan HumaDutRdLookup HumaDutRdStep.
From Huma Require Import HumaDutUpper HumaDutUChain.
Import Upper.
From Huma Require Import HumaDutUData HumaDutSeqDecode HumaDutStatusBits.
From Huma Require Import HumaDutNpcNextField.
Import NpcNextField.
Module NpcNextSlices.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Local Notation B := (PhysicalGuard.read d st).
Let x := word st 209152.
Hypothesis A:PhysicalGuard.active st.
Hypothesis E:LoadDecode.accepted st = true.
Lemma source211676 : G 1 (node 211676) (if jal x then field x 31 1 else 0).
Proof.
  pose proof (one d st H 211639 217 160 211242 _ _ (part 31 1) ltac:(vm_compute;reflexivity) (SeqDecode.jal d st H)
    (slice d st H 31 1 ltac:(lia) ltac:(lia) ltac:(lia))) as X211639.
  exact (bit_pair d st H 211654 211664 211676 221 680 246 114 247 379 211639 _ ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) A E X211639).
Qed.
Lemma source211729 : G 8 (node 211729) (if jal x then field x 12 8 else 0).
Proof.
  pose proof (LoadLogic.mux d st H 211692 217 161 8 211242 (part 12 8) (RV.lit 8 0) _ _ _ ltac:(vm_compute;reflexivity)
    ltac:(lia) (SeqDecode.jal d st H) (slice d st H 12 8 ltac:(lia) ltac:(lia) ltac:(lia)) (UData.zero d st 8 ltac:(lia))) as X211692.
  exact (UData.pair d st H 211703 211716 211729 8 221 681 246 115 247 380 211692 _ ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) A E X211692).
Qed.
Lemma source211778 : G 10 (node 211778) (if jal x then field x 21 10 else 0).
Proof.
  pose proof (LoadLogic.mux d st H 211740 217 162 10 211242 (part 21 10) (RV.lit 10 0) _ _ _ ltac:(vm_compute;reflexivity)
    ltac:(lia) (SeqDecode.jal d st H) (slice d st H 21 10 ltac:(lia) ltac:(lia) ltac:(lia)) (UData.zero d st 10 ltac:(lia))) as X211740.
  exact (UData.pair d st H 211755 211766 211778 10 221 682 246 116 247 381 211740 _ ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) A E X211740).
Qed.
Lemma source211216 : G 1 (node 211216) (if br x then field x 31 1 else 0).
Proof.
  pose proof (one d st H 211116 217 152 209777 _ _ (part 31 1) ltac:(vm_compute;reflexivity) (check d st H 209777 157 99 ltac:(vm_compute;reflexivity) ltac:(lia))
    (slice d st H 31 1 ltac:(lia) ltac:(lia) ltac:(lia))) as X211116.
  pose proof (extend d st H 1 211129 221 672 209772 (part 31 1) (node 211116) _ _ _ ltac:(vm_compute;reflexivity)
    ltac:(lia) _ (check d st H 209772 156 4195 ltac:(vm_compute;reflexivity) ltac:(lia)) (slice d st H 31 1 ltac:(lia) ltac:(lia) ltac:(lia)) X211116) as X211129.
  pose proof (extend d st H 1 211142 246 106 209769 (part 31 1) (node 211129) _ _ _ ltac:(vm_compute;reflexivity)
    ltac:(lia) _ (check d st H 209769 155 16483 ltac:(vm_compute;reflexivity) ltac:(lia)) (slice d st H 31 1 ltac:(lia) ltac:(lia) ltac:(lia)) X211129) as X211142.
  pose proof (extend d st H 1 211153 247 371 209754 (part 31 1) (node 211142) _ _ _ ltac:(vm_compute;reflexivity)
    ltac:(lia) _ (check d st H 209754 154 20579 ltac:(vm_compute;reflexivity) ltac:(lia)) (slice d st H 31 1 ltac:(lia) ltac:(lia) ltac:(lia)) X211142) as X211153.
  pose proof (extend d st H 1 211168 250 399 209749 (part 31 1) (node 211153) _ _ _ ltac:(vm_compute;reflexivity)
    ltac:(lia) _ (check d st H 209749 153 24675 ltac:(vm_compute;reflexivity) ltac:(lia)) (slice d st H 31 1 ltac:(lia) ltac:(lia) ltac:(lia)) X211153) as X211168.
  pose proof (extend d st H 1 211179 251 346 209744 (part 31 1) (node 211168) _ _ _ ltac:(vm_compute;reflexivity)
    ltac:(lia) _ (check d st H 209744 152 28771 ltac:(vm_compute;reflexivity) ltac:(lia)) (slice d st H 31 1 ltac:(lia) ltac:(lia) ltac:(lia)) X211168) as X211179.
  exact (bit_pair d st H 211191 211205 211216 266 181 267 723 268 146 211179 _ ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) A E X211179).
Qed.
Lemma source211367 : G 1 (node 211367) (if br x then field x 7 1 else if jal x then field x 20 1 else 0).
Proof.
  pose proof (one d st H 211252 217 159 211242 _ _ (part 20 1) ltac:(vm_compute;reflexivity) (SeqDecode.jal d st H)
    (slice d st H 20 1 ltac:(lia) ltac:(lia) ltac:(lia))) as X211252.
  pose proof (LoadLogic.mux d st H 211266 221 679 1 209777 (part 7 1) (node 211252) _ _ _ ltac:(vm_compute;reflexivity)
    ltac:(lia) (check d st H 209777 157 99 ltac:(vm_compute;reflexivity) ltac:(lia)) (slice d st H 7 1 ltac:(lia) ltac:(lia) ltac:(lia)) X211252) as X211266.
  pose proof (extend d st H 1 211280 246 113 209772 (part 7 1) (node 211266) _ _ _ ltac:(vm_compute;reflexivity)
    ltac:(lia) _ (check d st H 209772 156 4195 ltac:(vm_compute;reflexivity) ltac:(lia)) (slice d st H 7 1 ltac:(lia) ltac:(lia) ltac:(lia)) X211266) as X211280.
  pose proof (extend d st H 1 211290 247 378 209769 (part 7 1) (node 211280) _ _ _ ltac:(vm_compute;reflexivity)
    ltac:(lia) _ (check d st H 209769 155 16483 ltac:(vm_compute;reflexivity) ltac:(lia)) (slice d st H 7 1 ltac:(lia) ltac:(lia) ltac:(lia)) X211280) as X211290.
  pose proof (extend d st H 1 211305 250 406 209754 (part 7 1) (node 211290) _ _ _ ltac:(vm_compute;reflexivity)
    ltac:(lia) _ (check d st H 209754 154 20579 ltac:(vm_compute;reflexivity) ltac:(lia)) (slice d st H 7 1 ltac:(lia) ltac:(lia) ltac:(lia)) X211290) as X211305.
  pose proof (extend d st H 1 211317 251 353 209749 (part 7 1) (node 211305) _ _ _ ltac:(vm_compute;reflexivity)
    ltac:(lia) _ (check d st H 209749 153 24675 ltac:(vm_compute;reflexivity) ltac:(lia)) (slice d st H 7 1 ltac:(lia) ltac:(lia) ltac:(lia)) X211305) as X211317.
  pose proof (extend d st H 1 211328 266 188 209744 (part 7 1) (node 211317) _ _ _ ltac:(vm_compute;reflexivity)
    ltac:(lia) _ (check d st H 209744 152 28771 ltac:(vm_compute;reflexivity) ltac:(lia)) (slice d st H 7 1 ltac:(lia) ltac:(lia) ltac:(lia)) X211317) as X211328.
  exact (bit_pair d st H 211344 211355 211367 267 730 268 153 268 527 211328 _ ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) A E X211328).
Qed.
Lemma source211480 : G 6 (node 211480) (if br x then field x 25 6 else 0).
Proof.
  pose proof (LoadLogic.mux d st H 211383 217 153 6 209777 (part 25 6) (RV.lit 6 0) _ _ _ ltac:(vm_compute;reflexivity)
    ltac:(lia) (check d st H 209777 157 99 ltac:(vm_compute;reflexivity) ltac:(lia)) (slice d st H 25 6 ltac:(lia) ltac:(lia) ltac:(lia)) (UData.zero d st 6 ltac:(lia))) as X211383.
  pose proof (extend d st H 6 211393 221 673 209772 (part 25 6) (node 211383) _ _ _ ltac:(vm_compute;reflexivity)
    ltac:(lia) _ (check d st H 209772 156 4195 ltac:(vm_compute;reflexivity) ltac:(lia)) (slice d st H 25 6 ltac:(lia) ltac:(lia) ltac:(lia)) X211383) as X211393.
  pose proof (extend d st H 6 211406 246 107 209769 (part 25 6) (node 211393) _ _ _ ltac:(vm_compute;reflexivity)
    ltac:(lia) _ (check d st H 209769 155 16483 ltac:(vm_compute;reflexivity) ltac:(lia)) (slice d st H 25 6 ltac:(lia) ltac:(lia) ltac:(lia)) X211393) as X211406.
  pose proof (extend d st H 6 211421 247 372 209754 (part 25 6) (node 211406) _ _ _ ltac:(vm_compute;reflexivity)
    ltac:(lia) _ (check d st H 209754 154 20579 ltac:(vm_compute;reflexivity) ltac:(lia)) (slice d st H 25 6 ltac:(lia) ltac:(lia) ltac:(lia)) X211406) as X211421.
  pose proof (extend d st H 6 211430 250 400 209749 (part 25 6) (node 211421) _ _ _ ltac:(vm_compute;reflexivity)
    ltac:(lia) _ (check d st H 209749 153 24675 ltac:(vm_compute;reflexivity) ltac:(lia)) (slice d st H 25 6 ltac:(lia) ltac:(lia) ltac:(lia)) X211421) as X211430.
  pose proof (extend d st H 6 211443 251 347 209744 (part 25 6) (node 211430) _ _ _ ltac:(vm_compute;reflexivity)
    ltac:(lia) _ (check d st H 209744 152 28771 ltac:(vm_compute;reflexivity) ltac:(lia)) (slice d st H 25 6 ltac:(lia) ltac:(lia) ltac:(lia)) X211430) as X211443.
  exact (UData.pair d st H 211458 211468 211480 6 266 182 267 724 268 147 211443 _ ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) A E X211443).
Qed.
Lemma source211596 : G 4 (node 211596) (if br x then field x 8 4 else 0).
Proof.
  pose proof (LoadLogic.mux d st H 211495 217 154 4 209777 (part 8 4) (RV.lit 4 0) _ _ _ ltac:(vm_compute;reflexivity)
    ltac:(lia) (check d st H 209777 157 99 ltac:(vm_compute;reflexivity) ltac:(lia)) (slice d st H 8 4 ltac:(lia) ltac:(lia) ltac:(lia)) (UData.zero d st 4 ltac:(lia))) as X211495.
  pose proof (extend d st H 4 211506 221 674 209772 (part 8 4) (node 211495) _ _ _ ltac:(vm_compute;reflexivity)
    ltac:(lia) _ (check d st H 209772 156 4195 ltac:(vm_compute;reflexivity) ltac:(lia)) (slice d st H 8 4 ltac:(lia) ltac:(lia) ltac:(lia)) X211495) as X211506.
  pose proof (extend d st H 4 211519 246 108 209769 (part 8 4) (node 211506) _ _ _ ltac:(vm_compute;reflexivity)
    ltac:(lia) _ (check d st H 209769 155 16483 ltac:(vm_compute;reflexivity) ltac:(lia)) (slice d st H 8 4 ltac:(lia) ltac:(lia) ltac:(lia)) X211506) as X211519.
  pose proof (extend d st H 4 211532 247 373 209754 (part 8 4) (node 211519) _ _ _ ltac:(vm_compute;reflexivity)
    ltac:(lia) _ (check d st H 209754 154 20579 ltac:(vm_compute;reflexivity) ltac:(lia)) (slice d st H 8 4 ltac:(lia) ltac:(lia) ltac:(lia)) X211519) as X211532.
  pose proof (extend d st H 4 211543 250 401 209749 (part 8 4) (node 211532) _ _ _ ltac:(vm_compute;reflexivity)
    ltac:(lia) _ (check d st H 209749 153 24675 ltac:(vm_compute;reflexivity) ltac:(lia)) (slice d st H 8 4 ltac:(lia) ltac:(lia) ltac:(lia)) X211532) as X211543.
  pose proof (extend d st H 4 211559 251 348 209744 (part 8 4) (node 211543) _ _ _ ltac:(vm_compute;reflexivity)
    ltac:(lia) _ (check d st H 209744 152 28771 ltac:(vm_compute;reflexivity) ltac:(lia)) (slice d st H 8 4 ltac:(lia) ltac:(lia) ltac:(lia)) X211543) as X211559.
  exact (UData.pair d st H 211570 211582 211596 4 266 183 267 725 268 148 211559 _ ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) A E X211559).
Qed.
End Run.
End NpcNextSlices.
