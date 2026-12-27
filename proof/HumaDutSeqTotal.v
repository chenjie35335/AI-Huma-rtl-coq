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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutSeqFetch HumaDutFetchLine.
From Huma Require Import HumaDutSeqCompare.
From Huma Require Import HumaDutSeqBranches HumaDutSeqFault HumaDutReadTree.
Module SeqTotal.
Definition redirect st x :=
  let k := LoadHistory.key x in
  if 0x30200073 =? x then flag st 74196 else
  if 0x10200073 =? x then flag st 73407 else
  if 28771 =? k then Z.geb (SeqCompare.a st) (SeqCompare.b st) else
  if 24675 =? k then (SeqCompare.a st <? SeqCompare.b st) else
  if 20579 =? k then Z.geb (SeqCompare.signed (SeqCompare.a st)) (SeqCompare.signed (SeqCompare.b st)) else
  if 16483 =? k then (SeqCompare.signed (SeqCompare.a st) <? SeqCompare.signed (SeqCompare.b st)) else
  if 4195 =? k then negb (SeqCompare.a st =? SeqCompare.b st) else
  if 99 =? k then (SeqCompare.a st =? SeqCompare.b st) else
  if 103 =? k then true else (111 =? LoadHistory.opcode x).
Lemma resolve d st :
  observed d st -> PhysicalGuard.active st -> word st 208728 = 0 -> word st 99521 = 0 ->
  SeqBranches.redirect st (word st 209152) = redirect st (word st 209152).
Proof.
  intros H A I N.
  pose proof (SeqFault.clear d st H A I N) as X215609.
  destruct (SeqCompare.predicates d st H) as (C0 & C1 & C2 & C3 & C4 & C5).
  destruct (SeqFault.cascade d st H 215609 829 884 209744 215053 215599 829 310 215589 828 901 215574 828 792
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) _ _
    (decode_eq _ _ H 209744 198 152 28771 ltac:(vm_compute;reflexivity) ltac:(lia)) C5 X215609) as [X215574 B0].
  destruct (SeqFault.cascade d st H 215574 828 792 209749 215185 215565 828 681 215554 828 572 215544 828 462
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) _ _
    (decode_eq _ _ H 209749 198 153 24675 ltac:(vm_compute;reflexivity) ltac:(lia)) C4 X215574) as [X215544 B1].
  destruct (SeqFault.cascade d st H 215544 828 462 209754 215230 215529 828 357 215519 828 253 215508 828 150
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) _ _
    (decode_eq _ _ H 209754 198 154 20579 ltac:(vm_compute;reflexivity) ltac:(lia)) C3 X215544) as [X215508 B2].
  destruct (SeqFault.cascade d st H 215508 828 150 209769 215240 215493 828 46 215485 827 986 215474 827 879
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) _ _
    (decode_eq _ _ H 209769 198 155 16483 ltac:(vm_compute;reflexivity) ltac:(lia)) C2 X215508) as [X215474 B3].
  destruct (SeqFault.cascade d st H 215474 827 879 209772 215250 215464 827 776 215449 827 673 215439 827 569
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) _ _
    (decode_eq _ _ H 209772 198 156 4195 ltac:(vm_compute;reflexivity) ltac:(lia)) C1 X215474) as [X215439 B4].
  destruct (SeqFault.cascade d st H 215439 827 569 209777 215265 215429 827 464 215414 827 326 215406 827 185
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) _ _
    (decode_eq _ _ H 209777 198 157 99 ltac:(vm_compute;reflexivity) ltac:(lia)) C0 X215439) as [X215406 B5].
  destruct (SeqFault.check d st H 215406 827 185 209793 215360 215395 827 41 215385 483 66
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) _ _
    (decode_eq _ _ H 209793 198 158 103 ltac:(vm_compute;reflexivity) ltac:(lia))
    (tap_bit _ _ H 215360 826 740 ltac:(vm_compute;auto)) X215406) as [X215385 J].
  assert (Z0 : Select.good d st 1 (RV.lit 1 0) (Z.b2z false)) by (split;[cbn;lia|reflexivity]).
  assert (O : Select.good d st 1 (RV.lit 1 1) (Z.b2z true)) by (split;[cbn;lia|reflexivity]).
  pose proof (ReadTree.select_bit d st H 215370 481 924 215170 (RV.lit 1 0) (RV.lit 1 1) _ false true
    ltac:(vm_compute;reflexivity) (tap_bit _ _ H 215170 478 199 ltac:(vm_compute;auto)) Z0 O) as P.
  pose proof (ReadRoute.bit_value _ _ _ _ (gate_and d st H 215385 483 66 211242 215370 _ _
    ltac:(vm_compute;reflexivity) (SeqDecode.jal d st H) P)) as T.
  rewrite T in X215385.
  unfold hit in B0,B1,B2,B3,B4,B5,J.
  rewrite LoadHistory.canonical in B0,B1,B2,B3,B4,B5,J.
  unfold SeqBranches.redirect,SeqCompare.decision,redirect.
  destruct (0x30200073 =? _);[reflexivity|]. destruct (0x10200073 =? _);[reflexivity|].
  do 6 (lazymatch goal with |- (if ?q then _ else _) = _ =>
    destruct q; [match goal with M : true = true -> ?c = true -> flag st 215170 = true |- _ =>
      destruct c;[rewrite (M eq_refl eq_refl);reflexivity|reflexivity] end|] end).
  destruct (103 =? _);[exact (J eq_refl)|].
  destruct (111 =? _),(flag st 215170);try reflexivity;discriminate X215385.
Qed.
Definition taken prev st i := redirect st (FetchLine.instruction prev i).
Definition successor prev st i :=
  if taken prev st i then word st 74271 else (prior prev i pc pc_in + 4) mod 2^32.
Definition paths prev st i :=
  if negb (word st 208728 =? 0) then word prev 331438 = word st 224391
  else if negb (word st 99521 =? 0) then word prev 331438 = base (word st 99489)
  else if negb (word prev 89879 =? 0) then word prev 331438 = successor prev st i
  else if ctl prev i then target prev i = successor prev st i
  else taken prev st i = false /\ word prev (rvc i) = 0.
Lemma normal start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> word st 208728 = 0 -> word st 99521 = 0 ->
  SeqBranches.taken prev st i = taken prev st i.
Proof.
  intros L st prev i A I N. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (LoadFetch.fetch _ _ _ _ L A) as F. fold st i in F.
  unfold LoadDecode.accepted,flag in F. rewrite I,(NpcFetch.normal_fetch d st H A I N) in F.
  change (word st 209152 = LoadFetch.raw st i) in F.
  pose proof (FetchLine.previous _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L))) as J.
  fold prev st in J. unfold SeqBranches.taken,taken. rewrite <- J,<- F. exact (resolve d st H A I N).
Qed.
Theorem refine start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> paths prev st i -> NpcFetch.paths prev st i.
Proof.
  intros L st prev i A P. apply (SeqBranches.refine _ _ _ _ L A).
  change (SeqBranches.paths prev st i). unfold SeqBranches.paths,SeqBranches.successor.
  unfold paths,successor in P.
  destruct (word st 208728 =? 0) eqn:I;[|exact P].
  destruct (word st 99521 =? 0) eqn:N;[|exact P].
  apply Z.eqb_eq in I,N. pose proof (normal _ _ _ _ L A I N) as X.
  fold prev st i in X. now rewrite X.
Qed.
End SeqTotal.
Print Assumptions SeqTotal.refine.
