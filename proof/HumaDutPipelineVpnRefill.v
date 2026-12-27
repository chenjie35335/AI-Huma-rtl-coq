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
From Huma Require Import HumaDutPtwNextValid HumaDutPtwNextKeep HumaDutPtwNextAligned.
From Huma Require Import HumaDutArbBus HumaDutStqWrite HumaDutMatchFtqLogic HumaDutMatchDiagTrace
  HumaDutPtwNextDirect.
Import ArbBus StqWrite.
From Huma Require Import HumaDutPtwNextRefill.
Import PtwRefill.
From Huma Require Import HumaDutPtwNextTranslated HumaDutWalkNextBarePhase HumaDutPtwNextPpn.
Module PipelineVpnRefill.
Definition base := Cat (Cat (Cat early global) (Cat asid lvl)) (Cat (Cat vpn lvl) (Cat ppn perm)).
Definition header:=Cat (Wire 9 (Tap 235481 32 (Some 22) 848 840)) lvl.
Definition low49:=Cat (Cat (Wire 20 (Tap 158937 20 None 110 171)) lvl) (Cat ppn perm).
Definition other:=join 61 49 (join 12 10 (join 2 1 (RV.lit 1 1) (expr global)) (expr header)) (expr low49).
Definition incoming:=Cat (Wire 60 (Tap 330097 60 None 119 290)) base.
Definition resolved:=Cat (Zero 60) (Wire 61 (Tap 330035 61 None 162 395)).
Definition response st:=val st PtwTranslated.request.
Definition result st i:=cut (word st 262132) (i-29) 1.
Ltac split_bits :=
  repeat (rewrite cut_split by lia;
   match goal with |- context [if ?a <? ?b then _ else _] =>
     destruct (Z.ltb_spec a b);try lia end).
Ltac solve_bits i :=
  unfold result;cbn [val width PtwTranslated.request latch apply_resp client state_bus
    perm status ppn lvl early global asid vpn first base low49 incoming];
  destruct (Z_lt_ge_dec i 8);[|destruct (Z_lt_ge_dec i 28)];
  split_bits;f_equal;try lia.
Lemma latch_bit st i : 29<=i<49 -> cut (val st latch) (1+i) 1=result st i.
Proof. intro I. solve_bits i. Qed.
Lemma resp_bit st i : 29<=i<49 -> cut (val st apply_resp) (1+i) 1=result st i.
Proof.
  intro I. pose proof (latch_bit st i I) as L.
  change (cut (parts (val st (Cat (Wire 60 (Tap 159371 60 None 115 265)) early)) (val st client) 61 61) (1+i) 1=result st i) in L.
  change (cut (parts (val st (Cat (Wire 60 (Tap 330097 60 None 119 290)) early)) (val st client) 61 61) (1+i) 1=result st i).
  rewrite cut_split in L by lia.
  rewrite cut_split by (cbn [client width state_bus early global asid vpn lvl ppn perm status];lia).
  destruct (Z.ltb_spec (1+i) 61);[exact L|].
  change (61<=1+i) in H. lia.
Qed.
Lemma base_bit st i : 29<=i<49 -> cut (val st base) i 1=result st i.
Proof. intro I. solve_bits i. Qed.
Lemma first_bit st i : 29<=i<49 -> cut (val st first) i 1=result st i.
Proof.
  intro I. change (cut (parts (pick st 58 (Tap 330097 60 (Some 0) 119 290)) (val st base) 58 61) i 1=result st i).
  rewrite cut_split by lia. destruct (Z.ltb_spec i 61);[exact (base_bit _ _ I)|lia].
Qed.
Lemma other_bit st x i : word st 262132=word st 158937 -> 29<=i<49 ->
 cut (parts x (val st low49) 12 49) i 1=result st i.
Proof. intros P I. unfold result. rewrite P. cbn [val width low49 ppn lvl perm]. split_bits;f_equal;try lia. Qed.
Lemma incoming_bit st i : 29<=i<49 -> cut (val st incoming) i 1=result st i.
Proof.
  intro I. change (cut (parts (word st 330097) (val st base) 60 61) i 1=result st i).
  rewrite cut_split by lia. destruct (Z.ltb_spec i 61);[exact (base_bit _ _ I)|lia].
Qed.
Lemma held_bit st i : 29<=i<49 -> cut (val st held) i 1=field_at st 330061 (1+i).
Proof. intro I. exact (WalkPhase.nested (word st 330061) 1 119 i 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). Qed.
Lemma last_bit st i : 29<=i<49 -> cut (val st final_bus) (1+i) 1=field_at st 329877 i.
Proof. intro I. cbn [val width final_bus]. split_bits. unfold field_at. replace (1+i-1) with i by lia. reflexivity. Qed.
Lemma fill_bit st i : 29<=i<49 -> cut (val st fill) (1+i) 1=field_at st 330048 i.
Proof. intro I. cbn [val width fill]. split_bits. unfold field_at. replace (1+i-1) with i by lia. reflexivity. Qed.
End PipelineVpnRefill.

