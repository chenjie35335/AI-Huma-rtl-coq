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
From Huma Require Import HumaDutRobDoneRecovery HumaDutRobDoneCapacity HumaDutRobDoneOccupancy
 HumaDutRobDoneSpan HumaDutRobDoneStep HumaDutRobDoneCursor HumaDutRobDoneProgress
 HumaDutRobDoneRetention HumaDutRobDoneAllocation HumaDutRobDoneEnqueue
 HumaDutWbRobEdge HumaDutRetire.
From Huma Require Import HumaDutRobDoneOrigin HumaDutRobDoneRoom HumaDutWbRobRetained HumaDutMatchDecodeBus HumaDutMatchPipeEdge.
From Huma Require Import HumaDutNpcDeepLifeWindow.
From Huma Require Import HumaDutNpcDeepLifeBudget.
Module NpcDeepLifeShort.
Import RobRecover RobOccupancy WbRobRetained NpcDeepLifeWindow NpcDeepLifeBudget.
Definition short (s:nat->IFF) t k :=
 (k<t+16)%nat /\
 forall q,(t<q<k)%nat -> flag (fst(s q)) 57664=true ->
 offset (fst(s q))+1=Done.count (fst(s q)).
Lemma growth init env s t q :
 DutTrace.legal init env s q -> (t<q)%nat ->
 (forall p,(t<=p<q)%nat -> running env s p) ->
 (forall p,(t<p<q)%nat -> flag (fst(s p)) 57664=true ->
 offset (fst(s p))+1=Done.count (fst(s p))) ->
 0<incoming (fst(s t)) ->
 incoming (fst(s t))<=delta s t q<=8*(Z.of_nat q-Z.of_nat t).
Proof.
 induction q as [|q IH]; intros L Q R F I;[lia|].
 destruct (next _ _ _ _ L (R q ltac:(lia))) as (_ & _ & _ & C).
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 pose proof (proj1 (RobRoom.bounded _ _ H)) as B.
 assert (D:delta s t (S q)=delta s t q + incoming (fst(s q))).
 { unfold delta. cbn [consumed]. rewrite (proj2 (Nat.leb_le t q) ltac:(lia)).
   destruct (flag (fst(s q)) 57664) eqn:Y;[|lia].
   pose proof (suspended _ _ H Y). pose proof (RobRoom.recovered _ _ H Y).
   destruct (Nat.eq_dec t q) as [->|E];[lia|]. specialize (F q ltac:(lia) Y). lia. }
 destruct (Nat.eq_dec t q) as [->|E].
 - rewrite D. unfold delta. rewrite start. lia.
 - pose proof (IH (DutEdge.previous _ _ _ _ L) ltac:(lia)
     ltac:(intros;apply R;lia) ltac:(intros;apply F;auto;lia) I). lia.
Qed.
Theorem below init env s t k r :
 DutTrace.legal init env s k ->
 (forall p,(t<=p<k)%nat -> running env s p) ->
 0<=r<incoming (fst(s t)) -> short s t k -> bounded s t k r.
Proof.
 intros L R I [T F] q Q _.
 pose proof (prefix _ _ _ _ q L ltac:(lia)) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (proj1 (RobRoom.bounded _ _ H)).
 pose proof (growth init env s t q P ltac:(lia)
   ltac:(intros;apply R;lia) ltac:(intros;apply F;auto;lia) ltac:(lia)). lia.
Qed.
End NpcDeepLifeShort.
