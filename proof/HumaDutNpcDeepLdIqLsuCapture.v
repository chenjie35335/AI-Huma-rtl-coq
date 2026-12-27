From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import LoadLogic ReadZero.

From Huma Require Import HumaNative HumaDutBus HumaDutStq HumaDutStqWrite HumaDutPack HumaDutEdge
 HumaDutLdOwnerPins HumaDutLdOwnerUpdate HumaDutExLoadAgPins HumaDutExLoadArray.
Import ReadZero Bus Stq StqWrite Pack LoadLogic LdOwnerPins LdOwnerUpdate ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval HumaDutNpcDeepLdFree
 HumaDutNpcBankCheck HumaDutGuard.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutExLoadBank HumaDutNpcDeepLdIqLsuResult.

From Huma Require Import HumaDutNpcDeepLdIqLsuDataPins HumaDutNpcDeepLdIqLsuDataGate HumaDutExLoadMux.

From Huma Require Import HumaDutNpcDeepLdIqLsuFault HumaDutNpcDeepLdIqLsuBank HumaDutNpcDeepLdFree
 HumaDutExLoadResponse HumaDutReclaim HumaDutRobFlags.
Module NpcDeepLdIqLsuCapture.
Import ReadZero NpcBankCheck NpcDeepLdEval NpcDeepLdWires NpcDeepLdIqLsuDataPins
 NpcDeepLdIqLsuBank NpcDeepLdIqLsuFault NpcDeepLdIqLsuDataGate.
Local Opaque port wires.
Definition direct st q:=Z.testbit (val st q 13%nat) q.
Definition stored st q:=if NpcDeepLdFree.deferred st q && direct st q then val st q 14%nat else ExLoadBank.read st q.
Lemma capture init env s p q:
 DutTrace.legal init env s (S p) -> 0<=q<64 ->
 let st:=fst(s p) in let after:=fst(s(S p)) in
 allocated st q=false -> failed after q=false -> valid st q ->
 NpcDeepLdIqLsuResult.value after q=stored st q.
Proof.
 intros L Q st after A F B.
 pose proof (proj2 (NpcDeepLdIqLsuFault.step _ _ _ _ _ L Q A F)) as T.
 fold st in T.
 destruct (ExLoadMux.frame _ _ _ _ (DutEdge.previous _ _ _ _ L)) as (d&H&R).
 pose proof (NpcDeepLdIqLsuDataPins.correct q Q) as C.
 unfold data in C. rewrite Z2Nat.id in C by lia. cbv zeta in C.
 rewrite !andb_true_iff,Z.eqb_eq in C.
 destruct C as [[[_ [_ A12]] [[[A13 A14] A15] A16]] [[[[[A17 A18] A19] A20] A21] A22]].
 pose proof (NpcDeepLdWires.verified _ Q) as W. unfold NpcDeepLdWires.check in W.
 pose proof (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ W)))))))))))) as C57.
 unfold wiretest in C57,A13.
 pose proof (logical d st H _ _ _ _ _ (drive_ok _ _ _ _ A13)
   (tap_bit _ _ H _ _ _ (width_of _ _ _ (drive_ok _ _ _ _ C57)))
   (RobFlags.bit_at _ _ H (t (port q 13%nat) 64 q)
    ltac:(split;[exact (width_ok _ _ _ A14)|cbn [t Bus.offset Bus.size];lia]))) as D.
 assert (D0:PhysicalGuard.read d st (id (port q 12%nat)) (NpcDeepLdFree.deferred st q && direct st q)).
 { unfold direct,val. rewrite <-Reclaim.extract by lia. exact D. }
 assert (U:val st q 15%nat=stored st q).
 { unfold stored. rewrite <- (proj2 (outputs d st q H R Q B)).
   exact (ExLoadResponse.conditional d st H (port q 15%nat) 32 _ _ _ _ _ _ ltac:(lia)
      (drive_ok _ _ _ _ A16) D0 (PhysicalPc.get _ _ H _ _ _ _ (width_ok _ _ _ A15))
      (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (drive_ok _ _ _ _ A12)))). }
 pose proof (signal d st q H Q) as G. rewrite T in G.
 pose proof (mux32 d st _ _ _ _ H (drive_ok _ _ _ _ A19) G (width_ok _ _ _ A18)
   (width_of _ _ _ (drive_ok _ _ _ _ A16))) as J.
 subst after. rewrite (NpcDeepLdIqLsuResult.on_trace _ _ _ _ _ L Q). fold st. rewrite A,<-A22,<-U.
 unfold val. rewrite <-J. apply drive_ok in A21.
 destruct (R _ _ _ (input_ok _ A20)) as [v V].
 pose proof (StqWrite.flagbit d st H _ (proj1 (LdOwnerPins.valid _ Q))) as F0.
 change (PhysicalGuard.read d st (Stq.id (LdOwnerPins.alloc (LdOwnerPins.route q))) (allocated st q)) in F0.
 rewrite A in F0.
 destruct (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (drive_ok _ _ _ _ A19))) as [X E].
 apply (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ A21)).
 apply (compute _ _ H _ _ _ _ _ _ A21). apply resize_same;[lia|exact X|].
 unfold ref,op,node,ev,PhysicalGuard.read,rd in *. cbn [evalExpr]. unfold rd in *. subst st. rewrite F0,E,V. reflexivity.
Qed.
End NpcDeepLdIqLsuCapture.
