From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutRobDoneEnqueue.

From Huma Require Import HumaDutStq HumaDutStqWrite HumaDutRobDoneTally.
From Huma Require Import HumaDutGprIqCount HumaDutGprOpIqRoute HumaDutGprIqLayout HumaDutGprIqStage
 HumaDutGprIqOrder HumaDutGprIqActive HumaDutGprIqRequest.
From Huma Require Import HumaDutGprOpIqTree HumaDutGprOpIqPacket.
From Huma Require Import HumaDutGprIqOrder HumaDutMatchFtqLogic.

From Huma Require Import HumaDutStqFastTypeQBHeldIntTagStep HumaDutStqFastTypeQBHeldIntMaskPins
 HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBOr HumaDutStqFastTypeQBDispatch
 HumaDutStqFastTypeQBTrace HumaDutGprIqWrite HumaDutPipelineOccupancy.
Module StqFastTypeQBHeldIntFlow.
Import MatchExtract GprIqLayout GprIqStage StqFastTypeQBHeldIntTagStep.
Definition number st m:=Z.to_nat (GprIqRank.rank st m).
Definition fired st m:=RobEnqueue.active st m /\ StqWrite.flag_of st (GprIqRequest.fire m)=true.
Lemma pins m : (m<8)%nat ->
 let r:=StqFastTypeQBMatrix.source m in
 seek (GprOpIqTree.bus m) 38 32=Some (Stq.id r,0) /\ located (Stq.pg r) (Stq.ix r) (Stq.id r) 32.
Proof. intro M. do 8 (destruct m;[vm_compute;repeat split|]);lia. Qed.
Lemma loaded d st m i:observed d st -> fired st m -> (i<64)%nat ->
 (number st m<7)%nat -> pick st 1 (put i (number st m))=1 ->
 cut (take st i) 38 32=StqFastTypeQBOr.code st m.
Proof.
 intros H [B F] I J W. pose proof (proj1 B) as M.
 pose proof (proj1 (RobTally.range (GprIqRank.req st) m)) as V.
 pose proof (GprIqRequest.selected d st H m _ B F J (eq_sym (Z2Nat.id _ V))) as O.
 pose proof (GprIqOrder.selected _ _ H _ _ I J W) as Put.
 pose proof (GprIqActive.fire d _ i _ H I Put) as A.
 unfold take. rewrite A. unfold GprIqStage.fresh.
 rewrite (GprIqWrite.write _ _ _ _ H I Put),
  (GprOpIqRoute.forwarded _ _ H _ _ M O).
 rewrite GprOpIqPacket.low by lia.
 destruct (pins _ M) as [Y Q].
 pose proof (GprOpIqTree.well_bus _ M) as T. pose proof (proj1 (GprOpIqTree.wires _ M)) as U.
 rewrite (MatchExtract.extract _ _ 38 32 _ _ T ltac:(lia) ltac:(lia) ltac:(rewrite U;lia) Y).
 unfold cut. rewrite StqWrite.cut_zero by lia.
 exact (Z.mod_small _ _ (proj1 (PhysicalPc.get _ _ H _ _ _ _ Q))).
Qed.
Lemma deps d st i : observed d st -> (i<64)%nat ->
 pick st 32 (StqFastTypeQBHeldIntMaskPins.deps i)=cut (take st i) 38 32.
Proof.
 intros H I.
 destruct (verified _ I) as (T & W & D & F & V).
 destruct (fields _ I) as [Good Width].
 pose proof (MatchTree.evaluate _ _ _ H Good) as Old. rewrite Width in Old.
 pose proof (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux d st H _ _ _ 165 _ _ _ _ _ _ D ltac:(lia)
   (tap_bit _ _ H _ _ _ T) (PhysicalPc.get d st H _ _ _ _ W) Old)) as E.
 change (cut (word st (id (GprIqStage.source (cell i)))) 38 32=cut (take st i) 38 32).
 rewrite E. reflexivity.
Qed.
Theorem prior init env s k j m i b :
 DutTrace.legal init env s j -> (k<=j)%nat -> (i<64)%nat -> 0<=b<32 ->
 (forall q,(k<=q<j)%nat -> PipelineOccupancy.running env s q) ->
 (forall q,(k<q<=j)%nat -> GprIqStage.active (fst(s q)) i=false) ->
 let st:=fst(s k) in fired st m -> (number st m<7)%nat -> pick st 1 (put i (number st m))=1 ->
 StqFastTypeQBTrace.tagged s (Nat.max (S k) j) b k m ->
 contains (take (fst(s j)) i) b=true.
Proof.
 induction j as [|j IH]; intros L T I K P A st B J V [D C].
 - assert (E:k=O) by lia. subst k. destruct (Frame.at_edge _ _ _ _ L) as [d H].
   unfold contains. rewrite (loaded _ _ _ _ H B I J V),
     (StqFastTypeQBDispatch.chosen _ _ H m _ (proj1 (proj1 B)) K),D,(C O ltac:(lia)). reflexivity.
 - destruct (Nat.eq_dec (S j) k) as [E|E].
   + subst k. destruct (Frame.at_edge _ _ _ _ L) as [d H].
     unfold contains. rewrite (loaded _ _ _ _ H B I J V),
       (StqFastTypeQBDispatch.chosen _ _ H m _ (proj1 (proj1 B)) K),D,(C (S j) ltac:(lia)). reflexivity.
   + unfold take. rewrite (A (S j) ltac:(lia)).
     rewrite (proj2 (StqFastTypeQBHeldIntTagStep.step _ _ _ _ _ _ L I K (proj1 (P j ltac:(lia))))).
     rewrite (IH (DutEdge.previous _ _ _ _ L) ltac:(lia) I K ltac:(intros;apply P;lia)
       ltac:(intros;apply A;lia) B J V ltac:(split;[exact D|intros;apply C;lia])),(C j ltac:(lia)). reflexivity.
Qed.
End StqFastTypeQBHeldIntFlow.
