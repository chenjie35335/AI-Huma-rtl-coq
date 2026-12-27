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
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
From Huma Require Import HumaDutPtwNextPublish HumaDutPtwNextHistory HumaDutPtwNextPair.
Import PtwPublish PtwHistory PtwPair.
From Huma Require Import HumaDutPtwNextResponse.
Import PtwResponse.
Module PtwValid.
Record client := C { lane:row; ff:storage; req:link; consume:link;
  n_req:link; n_consume:link; prior:link; keep_q:link; mux_q:link }.
Definition data_c := C dtlb (Path (L 271556 874 304) (L 328628 818 921)
  (L 328623 818 749) (L 381165 8 569) (L 328622 818 435) (L 177426 818 142))
  (L 94047 807 235) (L 94049 807 251) (L 177416 807 255)
  (L 177414 807 272) (L 177415 807 292) (L 177417 807 313) (L 177425 817 964).
Definition inst_c := C itlb (Path (L 271565 874 313) (L 328548 818 923)
  (L 328543 818 751) (L 381128 8 532) (L 328542 818 437) (L 177445 818 144))
  (L 329871 391 750) (L 160116 393 170) (L 177435 393 173)
  (L 177433 400 28) (L 177434 403 405) (L 177436 406 702) (L 177444 817 966).
Definition cert c :=
  let b := lane c in let f := ff c in
  connected f 1 /\ atwidth (req c) 1 /\ atwidth (consume c) 1 /\
  drives (free b) 1 (VExprBinOp VBinLOr (op (req c)) (op (consume c))) /\
  drives (n_req c) 1 (VExprUniOp VUniNot (op (req c))) /\
  drives (n_consume c) 1 (VExprUniOp VUniNot (op (consume c))) /\
  drives (prior c) 1 (VExprBinOp VBinLAnd (op (out_q f)) (op (n_consume c))) /\
  drives (keep_q c) 1 (VExprBinOp VBinLAnd (op (prior c)) (op (n_req c))) /\
  drives (mux_q c) 1 (VExprBinOp VBinLOr (ctl (channel b)) (op (keep_q c))) /\
  drives (data f) 1 (VExprCond (op (cancel b)) (RV.lit 1 0) (op (mux_q c))).
Definition client_ok c := wired (lane c) /\ cert c.
Lemma checked : client_ok data_c /\ client_ok inst_c.
Proof.
  split;split; [exact (proj1 circuits)| |exact (proj2 circuits)|];vm_compute;repeat split.
Qed.
Definition ready st c := flag st (id (out_q (ff c))).
Definition reserve st c :=
  negb (cancelled st (lane c)) &&
  (push st (lane c) || (ready st c && negb (released st (lane c)))).

Lemma equation d st c : observed d st -> client_ok c ->
  PhysicalGuard.read d st (id (data (ff c))) (reserve st c).
Proof.
  intros H ((Base & C0 & _ & T & _) & F & R & V & Rel & N & X & Y & Z0 & M & D).
  pose proof (tap_bit _ _ H _ _ _ R) as A.
  pose proof (tap_bit _ _ H _ _ _ V) as B.
  pose proof (lor _ _ H _ _ _ _ _ _ _ Rel A B) as Free.
  pose proof (invert _ _ H _ _ _ _ _ N A) as NoReq.
  pose proof (invert _ _ H _ _ _ _ _ X B) as NoCons.
  assert (Q:atwidth (out_q (ff c)) 1) by (unfold atwidth,located;rewrite (proj1 F);split;reflexivity).
  pose proof (land _ _ H _ _ _ _ _ _ _ Y (tap_bit _ _ H _ _ _ Q) NoCons) as Old.
  pose proof (land _ _ H _ _ _ _ _ _ _ Z0 Old NoReq) as Prev.
  pose proof (lor _ _ H _ _ _ _ _ _ _ M (RobFlags.bit_at _ _ H _ T) Prev) as Next.
  pose proof (gate_drop _ _ H _ _ _ _ _ _ _ D (tap_bit _ _ H _ _ _ C0) Next) as Out.
  unfold reserve,released,ready. rewrite (ReadRoute.bit_value _ _ _ _ Free).
  rewrite negb_orb, andb_comm, (andb_comm (flag st (id (out_q (ff c))))).
  unfold push,cancelled. rewrite andb_comm.
  revert Out. destruct (flag st (id (req c))), (flag st (id (consume c))),
    (flag st (id (out_q (ff c)))); auto.
Qed.
Lemma valid_update start env snaps j c :
  DutTrace.legal start env snaps (S j) -> client_ok c ->
  let st:=fst (snaps j) in let after:=fst (snaps (S j)) in
  let en:=flag (env j) reset_n_id in
  ready after c = if en then reserve st c else false.
Proof.
  intros L C st after en. destruct (DutEdge.at_edge _ _ _ _ L) as [a0 [J D]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [K Q]]].
  assert (U:routed d st).
  { intros f i n T. unfold input_at in T.
    destruct (row_at inputs i n) as [[h w b addr e]|] eqn:E; [|contradiction].
    destruct addr; [contradiction|]. change (h=f) in T. subst f.
    destruct (Q _ _ _ E) as [v [_ X]]. eexists. exact (eq_trans (K _ _ _ E) X). }
  assert (R:rd d st 2 = value 1 (Z.b2z en)).
  { destruct (Q _ _ _ Retire.reset_row) as [v [W V]].
    change (0 <= v < 2) in W. change (sfind 2 (env j) = value 1 v) in V.
    pose proof (K _ _ _ Retire.reset_row) as Z0.
    change (rd d st 2 = sfind 2 (env j)) in Z0.
    unfold en,flag,word,reset_n_id. rewrite Z0,V.
    assert (v=0 \/ v=1) as [-> | ->] by lia;reflexivity. }
  unfold ready. unfold flag.
  rewrite (capture d st a0 after en (ff c) 1 _ H U R J D (proj1 (proj2 C)) ltac:(lia)
    (ReadTree.good_bit _ _ _ _ (equation d st c H C))).
  destruct en, (reserve st c);reflexivity.
Qed.
Theorem consistency start env snaps j c :
  DutTrace.legal start env snaps (S j) -> client_ok c ->
  let st:=fst (snaps (S j)) in
  ready st c = (bitSlice (record st (lane c)) 129 130 =? 1).
Proof.
  intros L W. induction j as [|j IH];cbv zeta;
    rewrite (valid_update _ _ _ _ _ L W), (update _ _ _ _ _ L (proj1 W)).
  - destruct L as (m & ins & outs & rows & M & I & O & E & _ & [_ Reset] & _).
    assert (R:flag (env 0%nat) reset_n_id=false) by (unfold flag,word;rewrite Reset;reflexivity).
    rewrite R. reflexivity.
  - pose proof (DutEdge.previous _ _ _ _ L) as Prev. specialize (IH Prev).
    destruct (flag (env (S j)) reset_n_id);[|reflexivity].
    unfold reserve,incoming. destruct (cancelled (fst (snaps (S j))) (lane c));[reflexivity|].
    destruct (push (fst (snaps (S j))) (lane c)).
    + rewrite (proj1 (pins _ _ _ _ Prev)). reflexivity.
    + destruct (released (fst (snaps (S j))) (lane c));cbn [negb andb orb]; rewrite ?andb_false_r, ?andb_true_r;auto.
Qed.

Theorem active start env snaps j c :
  DutTrace.legal start env snaps (S j) -> (c=data_c \/ c=inst_c) ->
  let st:=fst (snaps (S j)) in
  ready st c = true ->
  exists k, (0<k<=j)%nat /\ authorized (fst (snaps k)) (lane c)=true /\
    packet_origin snaps k (record st (lane c)).
Proof.
  intros L A st R.
  assert (W:client_ok c) by (destruct A as [->| ->];[exact (proj1 checked)|exact (proj2 checked)]).
  assert (C:lane c=dtlb \/ lane c=itlb) by (destruct A as [->| ->];[left|right];reflexivity).
  destruct (retained _ _ _ _ _ L C) as [E|(k & K & D & N & P & _)].
  - pose proof (consistency _ _ _ _ _ L W) as H. cbv zeta in H. fold st in H,E. rewrite E,R in H. discriminate.
  - exists k. split;[lia|auto].
Qed.
End PtwValid.
