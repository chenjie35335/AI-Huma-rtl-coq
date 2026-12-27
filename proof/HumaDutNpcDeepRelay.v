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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
Module NpcDeepRelay.
Import NpcDeepLaunch RobExecute RobIssueData ArbBus RobIssue.
Definition input_tap (l:bool) off :=
  Tap (address l) 257 (Some off) 744 (if l then 760 else 759).
Definition key l k := NpcNextBru.lane l k.
Definition sink (l:bool) k w :=
  Tap (key l k) w None 849 (Z.to_nat (key l k - 235972)).
Definition register l k off w := Capture.ff w (sink l k w) (input_tap l off).
Definition regs l :=
  register l 236633 0 5 /\ register l 236637 108 1 /\
  register l 236627 102 3 /\ register l 236629 63 32 /\
  register l 236634 225 32 /\ register l 236624 223 1 /\
  register l 236639 152 32 /\ register l 236641 120 32.
Lemma connections l : regs l.
Proof. destruct l;vm_compute;repeat constructor;discriminate. Qed.
Lemma new_issue d st l : observed d st -> flag st (issued l)=true ->
  word st (packet l) = val st (fresh l).
Proof.
  intros H Y. destruct (ready l) as [A B].
  pose proof (evaluate d st _ H A) as U. rewrite fresh_width in U.
  pose proof (evaluate d st _ H B) as V. rewrite held_width in V.
  assert (T:PhysicalGuard.read d st (issued l) true).
  { rewrite <- Y. apply (tap_bit d st H _ 510 (if l then 1137%nat else 1071%nat)).
    destruct l;vm_compute;auto. }
  pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ (link_eq l) ltac:(lia) T U V) as X.
  unfold word at 1. rewrite (WbBase.observed_pin d st (packet l) 257 _ (proj2 X)). reflexivity.
Qed.
Lemma sub x a b i w :
  0 <= a -> a<=i -> 0<w -> i+w<=a+b ->
  StqWrite.cut (StqWrite.cut x a b) (i-a) w = StqWrite.cut x i w.
Proof.
  intros A I W N.
  pose proof (MatchExtract.nested x a b (i-a) w A ltac:(lia) W ltac:(lia)) as P.
  replace (a+(i-a)) with i in P by lia. exact P.
Qed.
Definition sample st l k w off :=
  word st (key l k) = StqWrite.cut (val st (fresh l)) off w.
Lemma fields d st after l :
  observed d st -> DutEdge.updates d st after ->
  word st (address l) = val st (corrected l) ->
  flag st (issued l)=true ->
  forall k off w, register l k off w -> 0<w -> w<>6 ->
    (0<=off /\ off+w<=26 \/ 58<=off /\ off+w<=257) ->
    word after (key l k) = StqWrite.cut (val st (fresh l)) off w.
Proof.
  intros H U X Y k off w R W Z0 B.
  pose proof (Capture.capture _ _ _ H U _ _ _ R) as Q.
  unfold Capture.sample,Capture.shifted in Q. unfold input_tap in Q at 1.
  cbn [offset size] in Q. rewrite (proj2 (Z.eqb_neq _ _) Z0) in Q.
  change (word after (key l k) = StqWrite.cut (word st (address l)) off w) in Q.
  rewrite Q,X,<- (new_issue _ _ _ H Y).
  destruct B as [B|B].
  - pose proof (slice d st (corrected l) 0 26 (Some (incoming l)) H (good_packet l)
      ltac:(lia) ltac:(lia) ltac:(destruct l;vm_compute;discriminate)
      ltac:(destruct l;reflexivity)) as E.
    change (StqWrite.cut (val st (corrected l)) 0 26 = StqWrite.cut (word st (packet l)) 0 26) in E.
    rewrite <- (sub _ 0 26 off w ltac:(lia) ltac:(lia) W ltac:(lia)), E.
    apply sub;lia.
  - pose proof (slice d st (corrected l) 58 199 (Some (Tap (packet l) 257 (Some 58) 651 (if l then 546 else 545))) H (good_packet l)
      ltac:(lia) ltac:(lia) ltac:(destruct l;vm_compute;discriminate)
      ltac:(destruct l;reflexivity)) as E.
    change (StqWrite.cut (val st (corrected l)) 58 199 = StqWrite.cut (word st (packet l)) 58 199) in E.
    rewrite <- (sub _ 58 199 off w ltac:(lia) ltac:(lia) W ltac:(lia)),E.
    apply sub;lia.
Qed.
Definition x st (l:bool) := word st (if l then 332099 else 332184).
Definition y st (l:bool) := word st (if l then 330864 else 330912).
Definition pc st (l:bool) := word st (if l then 129980 else 129890).
Definition short st (l:bool) := flag st (if l then 130016 else 129925).
Definition imm st l := NpcDeepLaunch.field st l 75 32.
Definition func st l := NpcDeepLaunch.field st l 114 3.
Definition src st l := (NpcDeepLaunch.field st l 125 1 =? 1).
Definition middle l := Tap (channel l) 165 (Some 38) (if l then 320 else 296) (if l then 19 else 64).
Definition forwarded st after l :=
  NpcNextBru.op after l = opcode st l /\ NpcNextBru.src after l = src st l /\
  NpcNextBru.func after l = func st l /\ NpcNextBru.imm after l = imm st l /\
  NpcNextBru.addr after l = pc st l /\ NpcNextBru.short after l = short st l /\
  NpcNextBru.x after l = x st l /\ NpcNextBru.y after l = y st l /\
  NpcNextPacket.tag after l = RobIssueData.source st l.
Lemma unpack d st after l :
  observed d st -> DutEdge.updates d st after ->
  word st (address l) = val st (corrected l) ->
  flag st (issued l)=true -> forwarded st after l.
Proof.
  intros H U X Y. pose proof (fields _ _ _ _ H U X Y) as P.
  destruct (connections l) as (O&S&F&I&C&R&A&B).
  pose proof (proj1 (ready l)) as D.
  pose proof (slice d st (fresh l) 0 26 (Some (base l)) H D ltac:(lia) ltac:(lia)
    ltac:(rewrite fresh_width;lia) ltac:(destruct l;reflexivity)) as Low.
  pose proof (slice d st (fresh l) 26 82 (Some (middle l)) H D ltac:(lia) ltac:(lia)
    ltac:(rewrite fresh_width;lia) ltac:(destruct l;reflexivity)) as Mid.
  assert (LB:read st 26 (Some (base l)) = StqWrite.cut (word st (channel l)) 0 26) by (destruct l;reflexivity). rewrite LB in Low.
  change (StqWrite.cut (val st (fresh l)) 26 82 = StqWrite.cut (word st (channel l)) 38 82) in Mid.
  repeat split.
  - pose proof (P _ _ _ O ltac:(lia) ltac:(lia) ltac:(lia)) as Z0.
    rewrite <- (sub _ 0 26 0 5 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)),Low in Z0.
    exact (eq_trans Z0 (sub _ 0 26 0 5 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))).
  - pose proof (P _ _ _ S ltac:(lia) ltac:(lia) ltac:(lia)) as Z0.
    pose proof (slice d st (fresh l) 108 3 (Some (Tap (channel l) 165 (Some 125)
      (if l then 320 else 296) (if l then 19 else 64))) H D ltac:(lia) ltac:(lia)
      ltac:(rewrite fresh_width;lia) ltac:(destruct l;reflexivity)) as V.
    change (StqWrite.cut (val st (fresh l)) 108 3 = StqWrite.cut (word st (channel l)) 125 3) in V.
    rewrite <- (sub _ 108 3 108 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)),V in Z0.
    exact (f_equal (fun z => z =? 1) (eq_trans Z0 (sub _ 125 3 125 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)))).
  - pose proof (P _ _ _ F ltac:(lia) ltac:(lia) ltac:(lia)) as Z0.
    rewrite <- (sub _ 26 82 102 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)),Mid in Z0.
    exact (eq_trans Z0 (sub _ 38 82 114 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))).
  - pose proof (P _ _ _ I ltac:(lia) ltac:(lia) ltac:(lia)) as Z0.
    rewrite <- (sub _ 26 82 63 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)),Mid in Z0.
    exact (eq_trans Z0 (sub _ 38 82 75 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))).
  - pose proof (P _ _ _ C ltac:(lia) ltac:(lia) ltac:(lia)) as Z0.
    destruct l.
    + exact (eq_trans Z0 (slice d st _ 225 32 (Some (Tap 129980 32 None 348 133)) H D ltac:(lia) ltac:(lia)
        ltac:(rewrite fresh_width;lia) eq_refl)).
    + exact (eq_trans Z0 (slice d st _ 225 32 (Some (Tap 129890 32 None 324 44)) H D ltac:(lia) ltac:(lia)
        ltac:(rewrite fresh_width;lia) eq_refl)).
  - pose proof (P _ _ _ R ltac:(lia) ltac:(lia) ltac:(lia)) as Z0.
    destruct l.
    + exact (f_equal (fun z => z =? 1) (eq_trans Z0 (slice d st _ 223 1 (Some (Tap 130016 1 None 342 284)) H D ltac:(lia) ltac:(lia)
        ltac:(rewrite fresh_width;lia) eq_refl))).
    + exact (f_equal (fun z => z =? 1) (eq_trans Z0 (slice d st _ 223 1 (Some (Tap 129925 1 None 312 131)) H D ltac:(lia) ltac:(lia)
        ltac:(rewrite fresh_width;lia) eq_refl))).
  - pose proof (P _ _ _ A ltac:(lia) ltac:(lia) ltac:(lia)) as Z0.
    destruct l.
    + exact (eq_trans Z0 (slice d st _ 152 32 (Some (Tap 332099 32 None 650 806)) H D ltac:(lia) ltac:(lia)
        ltac:(rewrite fresh_width;lia) eq_refl)).
    + exact (eq_trans Z0 (slice d st _ 152 32 (Some (Tap 332184 32 None 650 805)) H D ltac:(lia) ltac:(lia)
        ltac:(rewrite fresh_width;lia) eq_refl)).
  - pose proof (P _ _ _ B ltac:(lia) ltac:(lia) ltac:(lia)) as Z0.
    destruct l.
    + exact (eq_trans Z0 (slice d st _ 120 32 (Some (Tap 330864 32 None 650 824)) H D ltac:(lia) ltac:(lia)
        ltac:(rewrite fresh_width;lia) eq_refl)).
    + exact (eq_trans Z0 (slice d st _ 120 32 (Some (Tap 330912 32 None 650 823)) H D ltac:(lia) ltac:(lia)
        ltac:(rewrite fresh_width;lia) eq_refl)).
  - assert (K:register l 236636 19 7) by (destruct l;vm_compute;repeat constructor;discriminate).
    pose proof (P _ _ _ K ltac:(lia) ltac:(lia) ltac:(lia)) as Z0.
    rewrite <- (sub _ 0 26 19 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)),Low in Z0.
    exact (eq_trans Z0 (sub _ 0 26 19 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))).
Qed.
Theorem issue start env snapshots j l :
  DutTrace.legal start env snapshots (S j) -> NpcNextPacket.issued (fst (snapshots (S j))) l = true ->
  let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
  (opcode st l = 0 \/ opcode st l = 2) /\ forwarded st after l.
Proof.
  intros L W st after. destruct (NpcDeepLaunch.recent _ _ _ _ _ L W) as [R I].
  destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [g [G [A D]]].
  pose proof (driven g st _ _ _ _ true G (eq_trans (A _ _ _ Retire.reset_row) (proj2 R))
    (good_packet l) ltac:(destruct l;vm_compute;reflexivity) (eqn_addr l)) as X.
  exact (conj (admitted _ _ _ H I) (unpack _ _ _ _ H U X I)).
Qed.
End NpcDeepRelay.
