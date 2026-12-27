From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutFtqPcBank HumaDutFtqPcIndex HumaDutFtqPcRead HumaDutRobDoneIssueData.
Import FtqPcBank FtqPcIndex FtqPcRead.
From Huma Require Import HumaDutNpcDeepIndex HumaDutNpcDeepRelay HumaDutDest HumaDutCapture HumaDutCapture0
  HumaDutStqPack HumaDutPclenBank HumaDutPclenRead HumaDutMatchFtqRead HumaDutMatchPort.
From Huma Require Import HumaDutNpcDeepPorts HumaDutStq HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutMatchFtqLogic HumaDutNpcDeepJalTarget HumaDutNpcDeepJalDirection HumaDutNpcDeepJalRelay.
Module NpcDeepJalRead.
Import NpcDeepIndex NpcDeepPorts NpcDeepJalRelay.
Definition directions (l:bool):= if l then
 Port (L 130019 324 40) (L 130026 328 88) (L 129981 328 86) (L 129982 333 37) (L 129984 338 158) 362750 446
 else Port (L 129930 296 905) (L 129933 301 135) (L 129898 301 133) (L 129900 304 315) (L 129908 307 205) 362740 436.
Definition targets (l:bool):= if l then
 Port (L 130019 324 40) (L 130026 328 88) (L 130029 328 89) (L 130032 333 39) (L 130040 338 160) 362754 450
 else Port (L 129930 296 905) (L 129933 301 135) (L 129935 301 136) (L 129936 304 317) (L 129940 307 207) 362744 440.
Definition taken (l:bool):=if l then L 129992 342 283 else L 129910 312 130.
Lemma pins l :
 NpcDeepIndex.wired (issue l) 6 8 (StqPack.expr NpcDeepJalDirection.array) (directions l) /\
 NpcDeepIndex.wired (issue l) 6 32 (StqPack.expr NpcDeepJalTarget.array) (targets l) /\
 drives (taken l) 1 (PclenRead.extract (op (result (directions l))) (tap_expr 3 (issue l 3))).
Proof. split;[apply verify|split;[apply verify|]];destruct l;vm_compute;reflexivity. Qed.
Definition dir st q a := PclenRead.lane_bit (word st (NpcDeepJalDirection.key q) mod 2^8) a=?1.
Definition target st q := word st (NpcDeepJalTarget.key q) mod 2^32.
Definition pc_at st q a := nth (Z.to_nat (q*8+a)) (FtqPcBank.contents st) 0.
Theorem read d st l : observed d st -> routed d st ->
 let q:=addr (issue l) st 6 in let a:=addr (issue l) st 3 in
 0<=q<64 /\ 0<=a<8 /\ direction st l=dir st q a /\ predicted st l=target st q /\
 NpcDeepRelay.pc st l=pc_at st q a.
Proof.
 intros H U q a. destruct (pins l) as (W&T&D).
 pose proof (address _ _ _ H (ready l) 6 (or_intror eq_refl)) as A.
 pose proof (good_tap d st H 3 _ ltac:(lia) (ready l 3 (or_introl eq_refl))) as B.
 change (0<=q<64) in A. split;[exact A|]. split;[exact (proj1 B)|]. split.
 - assert (Bound:0<=NpcDeepJalDirection.item st q<2^8) by (apply Z.mod_pos_bound;lia).
   pose proof (access (issue l) d st H (ready l) 6 8 _ (directions l) (NpcDeepJalDirection.item st q)
     (or_intror eq_refl) ltac:(lia) W U Bound
     (fun Q=>NpcDeepJalDirection.array_shift d st H _ _ A Q)) as E.
   pose proof (compute _ _ H _ _ _ _ _ _ D (PclenRead.shift_bit _ _ _ _ _ _ E B)) as R.
   rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ D))) in R.
   rewrite NpcDeepJalDirection.selected in R by exact A.
   assert (X:direction st l=flag st (id (taken l))) by (destruct l;reflexivity).
   rewrite X. unfold flag,word at 1. rewrite R. reflexivity.
 - split;[|exact (issuing _ _ _ H U)].
   assert (Bound:0<=NpcDeepJalTarget.item st q<2^32) by (apply Z.mod_pos_bound;lia).
   pose proof (access (issue l) d st H (ready l) 6 32 _ (targets l) (NpcDeepJalTarget.item st q)
     (or_intror eq_refl) ltac:(lia) T U Bound
     (fun Q=>NpcDeepJalTarget.array_shift d st H _ _ A Q)) as E.
   pose proof (MatchFtqBus.same _ _ _ _ _ E) as Z.
   rewrite NpcDeepJalTarget.selected in Z by exact A. destruct l;exact Z.
Qed.
End NpcDeepJalRead.
