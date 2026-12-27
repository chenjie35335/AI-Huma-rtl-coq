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
Module NoWrite.
Inductive form := Code | Full | Fence | Short | Rtype.
Definition expr f :=
  match f with
  | Code => code_expr
  | Full => node 209152
  | Fence => LdClass.sfence
  | Short => LdClass.short
  | Rtype => join 32 25 (tap_expr 7 (Tap 209152 32 (Some 25) 197 62))
      (join 25 12 (join 13 3 (RV.lit 10 0) (tap_expr 3 (Tap 209152 32 (Some 12) 197 62)))
        (join 12 7 (RV.lit 5 0) LdClass.opcode))
  end.
Definition candidate x := existsb (Z.eqb (x mod 128)) [3;15;19;23;51;55;103;111;115].
Record entry := Entry { pin: Z; ix: nat; lit: Z; kind: form }.
Definition valid t :=
  row_at cells 198 (ix t) = Some (eqn (pin t) (test (RV.lit 32 (lit t)) (expr (kind t)))) /\
  0 <= lit t < 2^32 /\ candidate (lit t) = true.
Definition entries := [
  Entry 209387 110 4111 Code;
  Entry 209402 111 28787 Code;
  Entry 209404 112 24691 Code;
  Entry 209413 113 20595 Code;
  Entry 209426 114 12403 Code;
  Entry 209427 115 8307 Code;
  Entry 209438 116 4211 Code;
  Entry 209449 117 301990003 Fence;
  Entry 209462 118 273678451 Full;
  Entry 209471 119 2065694835 Full;
  Entry 209472 120 807403635 Full;
  Entry 209487 121 270532723 Full;
  Entry 209496 122 33583155 Rtype;
  Entry 209511 123 33579059 Rtype;
  Entry 209517 124 33574963 Rtype;
  Entry 209522 125 33570867 Rtype;
  Entry 209537 126 33566771 Rtype;
  Entry 209540 127 33562675 Rtype;
  Entry 209545 128 33558579 Rtype;
  Entry 209562 129 33554483 Rtype;
  Entry 209564 130 1048691 Full;
  Entry 209569 131 115 Full;
  Entry 209585 132 15 Code;
  Entry 209587 133 28723 Rtype;
  Entry 209593 134 24627 Rtype;
  Entry 209608 135 1073762355 Rtype;
  Entry 209610 136 20531 Rtype;
  Entry 209617 137 16435 Rtype;
  Entry 209631 138 12339 Rtype;
  Entry 209633 139 8243 Rtype;
  Entry 209642 140 4147 Rtype;
  Entry 209655 141 1073741875 Rtype;
  Entry 209656 142 51 Rtype;
  Entry 209667 143 1073762323 Rtype;
  Entry 209679 144 20499 Rtype;
  Entry 209680 145 4115 Rtype;
  Entry 209693 146 28691 Code;
  Entry 209702 147 24595 Code;
  Entry 209703 148 16403 Code;
  Entry 209719 149 12307 Code;
  Entry 209726 150 8211 Code;
  Entry 209729 151 19 Code;
  Entry 209193 105 20483 Code;
  Entry 209204 106 16387 Code;
  Entry 209215 107 8195 Code;
  Entry 209216 108 4099 Code;
  Entry 209231 109 3 Code;
  Entry 209793 158 103 Code;
  Entry 211242 159 111 Short;
  Entry 211821 160 23 Short;
  Entry 211834 161 55 Short].
Lemma certificate : Forall valid entries.
Proof. repeat (apply Forall_cons; [unfold valid; vm_compute; repeat constructor; discriminate|]);apply Forall_nil. Qed.
Lemma mask d st f : observed d st ->
  exists x, ev d st (expr f) = value 32 x /\ x mod 128 = word st 209152 mod 128.
Proof.
  intro H.
  pose proof (proj2 (good_tap _ _ H 7 (Tap 209152 32 (Some 25) 197 62) ltac:(lia)
    ltac:(vm_compute; repeat constructor;discriminate))) as U.
  pose proof (proj2 (good_tap _ _ H 7 (Tap 209152 32 (Some 0) 197 62) ltac:(lia)
    ltac:(vm_compute; repeat constructor;discriminate))) as A.
  destruct f.
  - eexists;split;[exact (LoadLogic.decoded _ _ H)|].
    unfold decode. rewrite !LdClass.low,LdClass.low_slice by lia. reflexivity.
  - eexists;split;[exact (proj2 (get _ _ H 209152 32 197 62 ltac:(vm_compute;auto)))|reflexivity].
  - pose proof (proj2 (good_tap _ _ H 15 (Tap 209152 32 (Some 0) 197 62) ltac:(lia)
      ltac:(vm_compute; repeat constructor;discriminate))) as D.
    pose proof (join_value d st 10 15 (RV.lit 10 0) _ 0 _ ltac:(lia) ltac:(lia) eq_refl D) as M.
    eexists;split;[exact (join_value d st 7 25 _ _ _ _ ltac:(lia) ltac:(lia) U M)|].
    cbn [pick key offset]. rewrite !LdClass.low,LdClass.low_slice by lia. reflexivity.
  - eexists;split;[exact (join_value d st 25 7 (RV.lit 25 0) _ 0 _ ltac:(lia) ltac:(lia) eq_refl A)|].
    cbn [pick key offset]. rewrite LdClass.low,LdClass.low_slice by lia. reflexivity.
  - pose proof (proj2 (good_tap _ _ H 3 (Tap 209152 32 (Some 12) 197 62) ltac:(lia)
      ltac:(vm_compute; repeat constructor;discriminate))) as F.
    pose proof (join_value d st 10 3 (RV.lit 10 0) _ 0 _ ltac:(lia) ltac:(lia) eq_refl F) as B.
    pose proof (join_value d st 5 7 (RV.lit 5 0) _ 0 _ ltac:(lia) ltac:(lia) eq_refl A) as C.
    pose proof (join_value d st 13 12 _ _ _ _ ltac:(lia) ltac:(lia) B C) as M.
    eexists;split;[exact (join_value d st 7 25 _ _ _ _ ltac:(lia) ltac:(lia) U M)|].
    cbn [pick key offset]. rewrite !LdClass.low,LdClass.low_slice by lia. reflexivity.
Qed.
Lemma hit d st t : observed d st -> valid t -> flag st (pin t) = true ->
  candidate (word st 209152) = true.
Proof.
  intros H [T [C D]] B.
  destruct (mask d st (kind t) H) as [x [A X]].
  assert (F : flag st (pin t) = (lit t =? x mod 2^32)).
  { apply (ReadRoute.bit_value d st). apply (compute _ _ H _ _ _ _ _ _ T).
    unfold test,ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in A. rewrite A.
    change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((lit t mod 2^32) =? (x mod 2^32))))) =
          value 1 (Z.b2z (lit t =? x mod 2^32))).
    rewrite (Z.mod_small _ _ C). destruct (_ =? _);reflexivity. }
  rewrite F in B. apply Z.eqb_eq in B. rewrite B in D.
  unfold candidate in D. rewrite Z.mod_mod_divide in D by (exists 33554432;reflexivity).
  rewrite X in D. exact D.
Qed.
Lemma supplied d st : observed d st -> ResultRd.supplied st = true ->
  candidate (word st 209152) = true.
Proof.
  intros H S. apply andb_true_iff in S as [_ U].
  change (existsb (flag st) (map pin entries) = true) in U.
  apply existsb_exists in U as [k [K B]]. apply in_map_iff in K as [t [<- I]].
  exact (hit d st t H (proj1 (Forall_forall _ _) certificate t I) B).
Qed.
Definition skip x := negb (candidate x) || (bitSlice x 7 12 =? 0).
Lemma store_branch x : x mod 128 = 35 \/ x mod 128 = 99 -> skip x = true.
Proof. unfold skip,candidate. intros [->| ->];reflexivity. Qed.
Definition insn prev i := prior prev i instruction instruction_in.
Definition contract prev st i :=
  if CsrIrq.taken prev then True else
  if CsrIrq.synchronous prev then RobWrite.breakpoint prev i else
  if skip (insn prev i) then RobMask.writes prev i = false else RobWrite.normal prev st i.
Lemma reduce start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st ->
  (CsrIrq.taken prev = false -> PhysicalChecker.matching prev st i) ->
  contract prev st i -> RobWrite.contract prev st i.
Proof.
  intros L st prev i A M N.
  unfold contract in N. unfold RobWrite.contract.
  destruct (CsrIrq.taken prev) eqn:T;[exact N|].
  destruct (CsrIrq.synchronous prev);[exact N|].
  destruct (skip (insn prev i)) eqn:K;[|exact N].
  unfold RobWrite.normal,RobWrite.regno. rewrite N.
  split;[|intro B;exfalso;apply B;reflexivity].
  unfold WritePath.target. destruct (ResultRd.supplied st) eqn:S;[|reflexivity].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (supplied d st H S) as C.
  unfold ResultRd.supplied in S. apply andb_true_iff in S as [E _].
  pose proof (LoadFetch.fetch _ _ _ _ L A) as Y. fold st i in Y. rewrite E in Y.
  pose proof (FetchLine.previous _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L))) as X.
  fold st prev in X. rewrite Y,X,<- (M eq_refl (or_intror E)) in C.
  unfold skip,insn in K. rewrite C in K. cbn [negb orb] in K. apply Z.eqb_eq in K.
  unfold WritePath.field. rewrite K. destruct (ResultPath.chosen st);reflexivity.
Qed.
End NoWrite.
