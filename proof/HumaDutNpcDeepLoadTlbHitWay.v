From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck HumaDutMatchFtqLogic HumaDutReclaim
 HumaDutGuard HumaDutReadRoute.

From Huma Require Import HumaDutNpcDeepLoadTlbOne HumaDutNpcDeepLoadTlbMerge HumaNative
 HumaDutNpcDeepLoadTlbChannel HumaDutNpcDeepLoadTlbPort HumaDutNpcDeepLoadTlbLane
 HumaDutNpcDeepLoadTlbSv32 HumaDutNpcDeepBackLeast HumaDutPtwNext.
Module NpcDeepLoadTlbHitWay.
Import NpcDeepLoadTlbOne NpcDeepLoadTlbMerge NpcDeepLoadTlbLane NpcDeepLoadTlbChannel.
Definition any_hit i:=nth i [L 90357 573 415;L 90903 573 446;L 91451 573 451;L 91979 573 456] (L 0 0 0).
Definition total i:=nth i [L 90503 575 309;L 91050 766 10;L 91596 786 34;L 92124 787 749] (L 0 0 0).
Definition selected i:=nth i [L 90504 787 145;L 91051 787 151;L 91597 787 152;L 92125 787 750] (L 0 0 0).
Definition refill_data i:=nth i [L 288483 744 538;L 288483 744 538;L 287192 783 32;L 286634 787 198] (L 0 0 0).
Definition raw i:=Tap (id (refill_data i)) 122 (Some 1) (ReadZero.page (refill_data i)) (idx (refill_data i)).
Definition src i:=nth i [L 90489 787 128;L 91036 787 134;L 91582 787 135;L 92110 787 136] (L 0 0 0).
Definition head:=ArbBus.Cat (ArbBus.Wire 1 (Tap 271553 1 None 874 301))
 (ArbBus.Cat (ArbBus.Wire 20 (Tap 271552 20 None 874 300)) (ArbBus.Wire 8 (Tap 271555 8 None 874 303))).
Definition incoming i:=if Nat.eqb i 0 then head else ArbBus.Wire 29 (raw i).
Definition bundle f i:=
 let run:=NpcBankCheck.drive f in let shape:=NpcBankCheck.widthb f in
 run (any_hit i) 1 (VExprUniOp VUniOr (ArbBus.expr (bits i))) &&
 run (total i) 1 (VExprBinOp VBinLOr (op (refill i)) (op (any_hit i))) &&
 run (hit (wires i)) 1 (VExprBinOp VBinLAnd (node (nth i [90607;91156;91694;92224] 0)) (op (total i))) &&
 run (selected i) 29 (VExprCond (op (refill i)) (ArbBus.expr (incoming i)) (op (src i))) &&
 shape (src i) 29 && NpcBankCheck.busb f (incoming i).
Definition pages:=map Z.to_nat [573;575;577;744;783;787;765;786;874].
Definition dbmask:=Eval vm_compute in map (fun n=>existsb (Nat.eqb n) pages) (seq 0 875).
Definition active i:=nth i [L 90607 552 70;L 91156 555 68;L 91694 557 219;L 92224 560 219] (L 0 0 0).
Lemma facts i:(i<4)%nat ->
 bundle (ResultCheck.cache dbmask) i=true /\ id (src i)=encoded i /\
 id (selected i)=NpcDeepLoadTlbSv32.xlat i /\ id (active i)=nth i [90607;91156;91694;92224] 0 /\ atwidth (active i) 1.
Proof.
 assert (A:forallb (bundle (ResultCheck.cache dbmask)) (seq 0 4)=true) by (vm_compute;reflexivity).
 intro I. split;[exact (proj1 (forallb_forall _ _) A i (proj2 (in_seq 4 0 i) ltac:(lia)))|].
 do 4 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia.
Qed.

Lemma exists_way d st i:observed d st -> (i<4)%nat -> NpcDeepLoadTlbPort.cached st i=true ->
 flag st (id(refill i))=false ->
 word st (NpcDeepLoadTlbSv32.xlat i)=word st (encoded i) /\
 exists q,0<=q<64 /\ chosen st i q=true.
Proof.
 intros H I V R. destruct (facts _ I) as (A&S&X&Y&T).
 unfold bundle in A. rewrite !andb_true_iff in A. destruct A as [[[[[P B] C] D] E] F].
 apply NpcBankCheck.drive_ok in P,B,C,D. apply NpcBankCheck.width_ok in E. apply NpcBankCheck.bus_ok in F.
 pose proof (ArbBus.evaluate _ _ _ H F) as G0.
 assert (F0:ArbBus.width (incoming i)=29) by (unfold incoming;destruct (Nat.eqb _ _);reflexivity). rewrite F0 in G0.
 pose proof (tap_bit _ _ H _ _ _ (proj1(proj2(proj2(proj2(proj2(links i I))))))) as Z0.
 rewrite R in Z0.
 split.
 - rewrite <-X,<-S. exact (MatchFtqBus.same _ _ _ _ _ (mux _ _ H _ _ _ _ _ _ _ false _ _ D ltac:(lia) Z0
     G0 (PhysicalPc.get _ _ H _ _ _ _ E))).
 - rewrite <-Y in C.
   pose proof (ReadRoute.bit_value _ _ _ _ (PtwNext.land _ _ H _ _ _ _ _ _ _ C
    (tap_bit _ _ H _ _ _ T) (tap_bit _ _ H _ _ _ (width_of _ _ _ B)))) as D0.
   unfold NpcDeepLoadTlbPort.cached in V. rewrite D0 in V. apply andb_prop in V as [_ V].
   pose proof (ReadRoute.bit_value _ _ _ _ (PtwNext.lor _ _ H _ _ _ _ _ _ _ B Z0 (tap_bit _ _ H _ _ _ (width_of _ _ _ P)))) as H1.
   rewrite H1 in V. change (flag st (id(any_hit i))=true) in V.
   pose proof (proj1 (forallb_forall _ _) NpcDeepLoadTlbOne.checked i (proj2 (in_seq 4 0 i) ltac:(lia))) as G.
   unfold NpcDeepLoadTlbOne.check in G. rewrite !andb_true_iff,Z.eqb_eq in G. destruct G as [[[[G W] _] _] _].
   pose proof (ArbBus.evaluate _ _ _ H (NpcBankCheck.bus_ok _ _ G)) as M. rewrite W in M.
   set (x:=ArbBus.val st (bits i)) in *. destruct M as [U O].
   assert (NZ:x<>0).
   { intro L. rewrite L in O. assert (Q:PhysicalGuard.read d st (id (any_hit i)) false).
     { apply (compute _ _ H _ _ _ _ _ _ P). unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in O. rewrite O. reflexivity. }
     rewrite (ReadRoute.bit_value _ _ _ _ Q) in V. discriminate. }
   destruct (NpcDeepBackLeast.marked x 64%nat ltac:(change (0<x<2^64);lia)) as (q&Q&M).
   exists (Z.of_nat q). split;[lia|].
   change ((bitSlice (word st (id(out i))) (Z.of_nat q) (Z.of_nat q+1)=?1)=true).
   rewrite Reclaim.extract, (data _ _ _ H I) by lia. exact M.
Qed.
End NpcDeepLoadTlbHitWay.
