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
From Huma Require Import HumaDutNpcNextSlices HumaDutUMux.
Import NpcNextSlices.
From Huma Require Import HumaDutNpcNextChain HumaDutNpcNextDirect HumaDutNpcNextIndirect
  HumaDutSeqFetch HumaDutUValue.
Module NpcNextImm.
Definition enabled x := br x || jalr x || jal x.
Definition immediate x := if br x then NpcNextDirect.offset_b x
  else if jalr x then NpcNextIndirect.immediate x else NpcNextDirect.offset_j x.
Lemma control x : enabled x = true -> NpcNextChain.control x.
Proof.
  unfold enabled,br,jalr,jal,NpcNextChain.control. rewrite !orb_true_iff.
  assert (D: LoadHistory.opcode x=x mod 128).
  { unfold LoadHistory.opcode. rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r. reflexivity. }
  intros [[ [E|[E|[E|[E|[E|E]]]]]|E]|E]; apply Z.eqb_eq in E;
    try (rewrite <- D,<- SeqFetch.key_low,<- E;first [left;reflexivity|right;left;reflexivity]).
  rewrite <- D,<- E. right;right;reflexivity.
Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Let x := word st 209152.
Lemma leaf k w p n: located p n k w -> G w (node k) (word st k).
Proof. apply (get d st H k w p n). Qed.
Lemma available : exists j i b,
  G 32 UMux.jimm j /\ G 32 UMux.iimm i /\ G 32 UMux.bimm b.
Proof.
  eexists _,_,_. split; [|split].
  - exact (join_ok d st 12 20 _ _ _ _ ltac:(lia) ltac:(lia)
      (join_ok d st 11 1 _ _ _ _ ltac:(lia) ltac:(lia)
      (leaf 211802 11 250 407 ltac:(vm_compute;auto))
      (leaf 211676 1 247 379 ltac:(vm_compute;auto)))
      (join_ok d st 9 11 _ _ _ _ ltac:(lia) ltac:(lia)
      (join_ok d st 8 1 _ _ _ _ ltac:(lia) ltac:(lia)
      (leaf 211729 8 247 380 ltac:(vm_compute;auto))
      (leaf 211367 1 268 527 ltac:(vm_compute;auto)))
      (join_ok d st 10 1 _ _ _ _ ltac:(lia) ltac:(lia)
      (leaf 211778 10 247 381 ltac:(vm_compute;auto))
      (UData.zero d st 1 ltac:(lia))))).
  - exact (join_ok d st 20 12 _ _ _ _ ltac:(lia) ltac:(lia)
      (leaf 210915 20 348 594 ltac:(vm_compute;auto))
      (leaf 210895 12 346 534 ltac:(vm_compute;auto))).
  - exact (join_ok d st 20 12 _ _ _ _ ltac:(lia) ltac:(lia)
      (join_ok d st 19 1 _ _ _ _ ltac:(lia) ltac:(lia)
      (leaf 211620 19 268 522 ltac:(vm_compute;auto))
      (leaf 211216 1 268 146 ltac:(vm_compute;auto)))
      (join_ok d st 7 5 _ _ _ _ ltac:(lia) ltac:(lia)
      (join_ok d st 1 6 _ _ _ _ ltac:(lia) ltac:(lia)
      (leaf 211367 1 268 527 ltac:(vm_compute;auto))
      (leaf 211480 6 268 147 ltac:(vm_compute;auto)))
      (join_ok d st 4 1 _ _ _ _ ltac:(lia) ltac:(lia)
      (leaf 211596 4 268 148 ltac:(vm_compute;auto))
      (UData.zero d st 1 ltac:(lia))))).
Qed.
Lemma selector j i b :
  G 32 UMux.jimm j -> G 32 UMux.iimm i -> G 32 UMux.bimm b ->
  G 32 (node 212031) (if br x then b else if jalr x then i else if jal x then j else word st 211931).
Proof.
  intros J I B.
  pose proof (LoadLogic.mux d st H 211943 269 644 32 211242 UMux.jimm (node 211931) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) (SeqDecode.jal d st H) J
    (get d st H 211931 32 266 189 ltac:(vm_compute;auto))) as X211943.
  pose proof (LoadLogic.mux d st H 211955 352 412 32 209793 UMux.iimm (node 211943) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) (check d st H 209793 158 103 ltac:(vm_compute;reflexivity) ltac:(lia))
    I X211943) as X211955.
  pose proof (LoadLogic.mux d st H 211971 355 551 32 209777 UMux.bimm (node 211955) _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia)
    (check d st H 209777 157 99 ltac:(vm_compute;reflexivity) ltac:(lia)) B X211955) as X211971.
  pose proof (extend d st H 32 211981 356 372 209772 UMux.bimm (node 211971) _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) _
    (check d st H 209772 156 4195 ltac:(vm_compute;reflexivity) ltac:(lia)) B X211971) as X211981.
  pose proof (extend d st H 32 211994 357 384 209769 UMux.bimm (node 211981) _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) _
    (check d st H 209769 155 16483 ltac:(vm_compute;reflexivity) ltac:(lia)) B X211981) as X211994.
  pose proof (extend d st H 32 212009 358 374 209754 UMux.bimm (node 211994) _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) _
    (check d st H 209754 154 20579 ltac:(vm_compute;reflexivity) ltac:(lia)) B X211994) as X212009.
  pose proof (extend d st H 32 212018 359 136 209749 UMux.bimm (node 212009) _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) _
    (check d st H 209749 153 24675 ltac:(vm_compute;reflexivity) ltac:(lia)) B X212009) as X212018.
  pose proof (extend d st H 32 212031 360 135 209744 UMux.bimm (node 212018) _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) _
    (check d st H 209744 152 28771 ltac:(vm_compute;reflexivity) ltac:(lia)) B X212018) as X212031.
  exact X212031.
Qed.
Lemma agree e u v : G 32 e u -> G 32 e v -> u=v.
Proof. intros [_ U] [_ V]. rewrite U in V. now inversion V. Qed.
Lemma bus : PhysicalGuard.active st -> LoadDecode.accepted st = true ->
  enabled x = true -> word st 21386 = immediate x.
Proof.
  intros A E K.
  destruct available as (j&i&b&J&I&B).
  pose proof (selector _ _ _ J I B) as X.
  assert (T:G 32 (node 212031) (immediate x)).
  { unfold enabled in K. unfold immediate.
    destruct (br x) eqn:Q.
    - rewrite (agree _ _ _ B (NpcNextDirect.branch d st H A E Q)) in X. exact X.
    - destruct (jalr x) eqn:R.
      + rewrite (agree _ _ _ I (NpcNextIndirect.operand d st H A E R)) in X. exact X.
      + change (jal x=true) in K. rewrite (agree _ _ _ J (NpcNextDirect.jump d st H A E Q K)) in X. rewrite K in X. exact X. }
  pose proof (NpcNextChain.chain d st H _ (control _ K) T) as Z0.
  pose proof (UData.pair d st H 212440 212451 21386 32 458 369 463 221 465 217 212425 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(lia) A E Z0) as Y.
  exact (UValue.pin_value _ _ H 21386 465 217 _ ltac:(vm_compute;auto) (proj2 Y)).
Qed.
End Run.
End NpcNextImm.
