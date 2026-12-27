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

From Huma Require Import HumaDutNpcDeepStaTlbOne HumaDutNpcDeepStaTlbMerge HumaNative
 HumaDutNpcDeepStaTlbChannel HumaDutNpcDeepStaTlbPort HumaDutNpcDeepStaTlbLane
 HumaDutNpcDeepStaTlbSv32 HumaDutNpcDeepBackLeast HumaDutPtwNext.
Module NpcDeepStaTlbHitWay.
Import NpcDeepStaTlbOne NpcDeepStaTlbMerge NpcDeepStaTlbLane NpcDeepStaTlbChannel.
Definition any_hit i:=nth i [L 92519 523 503;L 93063 523 505;L 93783 523 507] (L 0 0 0).
Definition total i:=nth i [L 92666 795 466;L 93207 802 375;L 93931 806 647] (L 0 0 0).
Definition selected i:=nth i [L 92667 795 467;L 93208 802 376;L 93932 806 648] (L 0 0 0).
Definition refill_data i:=nth i [L 286013 794 742;L 285424 801 383;L 284900 805 139] (L 0 0 0).
Definition raw i:=Tap (id (refill_data i)) 122 (Some 1) (ReadZero.page (refill_data i)) (idx (refill_data i)).
Definition src i:=nth i [L 92653 786 120;L 93194 786 121;L 93914 786 122] (L 0 0 0).
Definition bundle f i:=
 let run:=NpcBankCheck.drive f in let shape:=NpcBankCheck.widthb f in
 run (any_hit i) 1 (VExprUniOp VUniOr (ArbBus.expr (bits i))) &&
 run (total i) 1 (VExprBinOp VBinLOr (op (refill i)) (op (any_hit i))) &&
 run (hit (wires i)) 1 (VExprBinOp VBinLAnd (node (nth i [92772;93304;94045] 0)) (op (total i))) &&
 run (selected i) 29 (VExprCond (op (refill i)) (tap_expr 29 (raw i)) (op (src i))) &&
 shape (src i) 29 && shape (refill_data i) 122.
Definition pages:=map Z.to_nat [523;786;794;795;796;801;802;805;806].
Definition dbmask:=Eval vm_compute in map (fun n=>existsb (Nat.eqb n) pages) (seq 0 807).
Definition active i:=nth i [L 92772 512 243;L 93304 512 534;L 94045 512 825] (L 0 0 0).
Lemma facts i:(i<3)%nat ->
 bundle (ResultCheck.cache dbmask) i=true /\ id (src i)=encoded i /\
 id (selected i)=NpcDeepStaTlbSv32.xlat i /\ id (active i)=nth i [92772;93304;94045] 0 /\ atwidth (active i) 1.
Proof.
 assert (A:forallb (bundle (ResultCheck.cache dbmask)) (seq 0 3)=true) by (vm_compute;reflexivity).
 intro I. split;[exact (proj1 (forallb_forall _ _) A i (proj2 (in_seq 3 0 i) ltac:(lia)))|].
 do 3 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia.
Qed.

Lemma exists_way d st i:observed d st -> (i<3)%nat -> NpcDeepStaTlbPort.cached st i=true ->
 flag st (id(refill i))=false ->
 word st (NpcDeepStaTlbSv32.xlat i)=word st (encoded i) /\
 exists q,0<=q<64 /\ chosen st i q=true.
Proof.
 intros H I V R. destruct (facts _ I) as (A&S&X&Y&T).
 unfold bundle in A. rewrite !andb_true_iff in A. destruct A as [[[[[P B] C] D] E] F].
 apply NpcBankCheck.drive_ok in P,B,C,D. apply NpcBankCheck.width_ok in E,F.
 pose proof (tap_bit _ _ H _ _ _ (proj1(proj2(proj2(proj2(proj2(links i I))))))) as Z0.
 rewrite R in Z0.
 split.
 - rewrite <-X,<-S. exact (MatchFtqBus.same _ _ _ _ _ (mux _ _ H _ _ _ _ _ _ _ false _ _ D ltac:(lia) Z0
     (good_tap _ _ H 29 (raw i) ltac:(lia) ltac:(split;[exact F|cbn [raw offset size];lia])) (PhysicalPc.get _ _ H _ _ _ _ E))).
 - rewrite <-Y in C.
   pose proof (ReadRoute.bit_value _ _ _ _ (PtwNext.land _ _ H _ _ _ _ _ _ _ C
    (tap_bit _ _ H _ _ _ T) (tap_bit _ _ H _ _ _ (width_of _ _ _ B)))) as D0.
   unfold NpcDeepStaTlbPort.cached in V. rewrite D0 in V. apply andb_prop in V as [_ V].
   pose proof (ReadRoute.bit_value _ _ _ _ (PtwNext.lor _ _ H _ _ _ _ _ _ _ B Z0 (tap_bit _ _ H _ _ _ (width_of _ _ _ P)))) as H1.
   rewrite H1 in V. change (flag st (id(any_hit i))=true) in V.
   pose proof (proj1 (forallb_forall _ _) NpcDeepStaTlbOne.checked i (proj2 (in_seq 3 0 i) ltac:(lia))) as G.
   unfold NpcDeepStaTlbOne.check in G. rewrite !andb_true_iff,Z.eqb_eq in G. destruct G as [[[[G W] _] _] _].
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
End NpcDeepStaTlbHitWay.
