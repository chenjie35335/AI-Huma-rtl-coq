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

From Huma Require Import HumaNative HumaDutBus HumaDutStq HumaDutStqUpdate HumaDutStqWrite
 HumaDutPack HumaDutEdge HumaDutLdOwnerRead HumaDutLdOwnerPins HumaDutLdOwnerUpdate
 HumaDutExLoadAgPins HumaDutExLoadArray.
Import ReadZero Bus Stq StqUpdate StqWrite Pack LoadLogic LdOwnerRead LdOwnerPins LdOwnerUpdate
 ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdEval HumaDutResultCheck HumaDutNpcBankCheck HumaDutGuard.
From Huma Require Import HumaDutStore.
Import NativeStore.
From Huma Require Import HumaDutNpcDeepLdIqLsuMark HumaDutPc.

From Huma Require Import HumaDutNpcDeepLdIqLsuDataPins HumaDutExLoadMux.
From Huma Require Import HumaDutNpcDeepLdIqLsuFaultBit HumaDutExLoadResponse.
From Huma Require Import HumaDutNpcDeepLdIqLsuFault HumaDutPipelineLoadBarePins HumaDutStqStaMode HumaDutWbRobRetained HumaDutWbRobGeneration HumaDutNpcDeepStaTlbStable.
From Huma Require Import HumaDutNpcDeepLdIqLsuStage HumaDutNpcDeepLdIqLsuTlMux HumaDutNpcDeepLdIqLsuTlPins HumaDutReadRoute
 HumaDutNpcDeepStaTlbLdArray HumaDutNpcDeepStaTlbLdGate HumaDutNpcDeepStaTlbPins
 HumaDutNpcDeepStaTlbOwner HumaDutCsrIrq HumaDutLdOwnerHistory.
Module PipelineDrobLd.
Import ReadZero NpcDeepLdIqLsuStage NpcDeepLdIqLsuTlPins NpcDeepLdIqLsuTlMux NpcDeepStaTlbLdArray.
Lemma low d st q:observed d st -> 0<=q<64 ->
 NpcDeepStaTlbOwner.avoids st (LdOwnerRead.index st q) NpcDeepStaTlbPins.lanes ->
 (forall i,(14<=i<18)%nat -> NpcDeepStaTlbLdGate.sent st i ->
   pick st 7 (NpcDeepStaTlbPins.rob (lane i))=LdOwnerRead.index st (row st i)) ->
 (NpcDeepLdIqLsuFault.incoming st q=?1)=false.
Proof.
 intros H Q Quiet Src.
 assert (Clean:forall i,(14<=i<18)%nat -> target st q i=true -> flag st (id(fault(line1 i)))=false).
 { intros i I T. apply not_true_iff_false. intro F.
   destruct (NpcDeepStaTlbLdGate.check _ I) as [A B].
   destruct (verified i I) as (_&_&_&_&_&_&_&_&_&_&_&V&_).
   pose proof (ReadRoute.bit_value _ _ _ _ (CsrIrq.lor _ _ H _ _ _ _ _ _ _ B
     (tap_bit _ _ H _ _ _ (width_of _ _ _ A)) (tap_bit _ _ H _ _ _ (width_of _ _ _ V)))) as G.
   rewrite F,orb_true_r in G.
   assert (D:In (lane i) NpcDeepStaTlbPins.lanes).
   { unfold lane. apply nth_In. change (20-i<7)%nat. lia. }
   apply (Quiet _ D G). rewrite (Src i I G). unfold target in T. apply andb_prop in T as [_ R].
   apply Z.eqb_eq in R. change (row st i=q) in R. now rewrite R. }
 assert (P:forall i,(14<=i<18)%nat -> (field33 st q i =?1)=false).
 { induction i as [|i IH];intro I;[lia|].
   rewrite (NpcDeepLdIqLsuTlMux.mux d st q H Q (S i) I). destruct (target st q (S i)) eqn:T;[exact (Clean _ I T)|].
   destruct (Nat.eqb_spec (S i) 14);[reflexivity|].
   replace (S i-1)%nat with i by lia. apply IH;lia. }
 pose proof (P 17%nat ltac:(lia)) as Z. unfold field33 in Z. rewrite (proj1 (wires _ 17%nat Q ltac:(lia))) in Z. exact Z.
Qed.

Import NpcDeepLdIqLsuFault ReadZero NpcBankCheck NpcDeepLdEval NpcDeepLdIqLsuMark NpcDeepLdIqLsuDataPins.
Lemma forward init env s p q:
 DutTrace.legal init env s (S p) -> 0<=q<64 -> (allocated (fst(s p)) q=true \/ (incoming (fst(s p)) q=?1)=false) ->
 (allocated (fst(s p)) q=true \/ failed (fst(s p)) q=false) -> failed (fst(s(S p))) q=false.
Proof.
 intros L Q D0 Safe. set (st:=fst(s p)) in *.
 unfold failed,flag. change ((NpcDeepLdIqLsuFaultBit.value (fst(s(S p))) q=?1)=false).
 rewrite (NpcDeepLdIqLsuFaultBit.on_trace _ _ _ _ _ L Q). fold st.
 destruct (allocated st q) eqn:A;[reflexivity|]. destruct Safe as [E|F];[discriminate E|].
 pose proof (proj1 (forallb_forall _ _) NpcDeepLdIqLsuFault.valid (Z.to_nat q) ltac:(apply in_seq;lia)) as C.
 unfold NpcDeepLdIqLsuFault.test in C. rewrite Z2Nat.id in C by lia. cbv zeta in C. rewrite !andb_true_iff in C.
 destruct C as [[[[I U] D] B] W]. apply drive_ok in D. apply drive_ok in U.
 destruct (ExLoadMux.frame _ _ _ _ (DutEdge.previous _ _ _ _ L)) as (d&H&R).
 pose proof (signal d st q H Q) as G.
 assert (Y:word st (id (path q 1%nat))=if incoming st q=?1 then 1 else word st (ff q 10)).
 { refine (ExLoadResponse.conditional d st H (path q 1%nat) 1 _ _ _ (incoming st q =? 1) 1 (word st (ff q 10)) ltac:(lia) D G _ _).
   - split;[lia|reflexivity].
   - exact (PhysicalPc.get _ _ H _ _ _ _ (width_ok _ _ _ W)). }
 assert (Clean:word st (id (out q))=word st (id (path q 1%nat))).
 { destruct (R _ _ _ (input_ok _ I)) as [v V].
   pose proof (StqWrite.flagbit d st H _ (proj1 (LdOwnerPins.valid _ Q))) as F0.
   change (PhysicalGuard.read d st (Stq.id (LdOwnerPins.alloc (LdOwnerPins.route q))) (allocated st q)) in F0.
   rewrite A in F0.
   destruct (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D)) as [X E].
   apply (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ U)).
   apply (compute _ _ H _ _ _ _ _ _ U). apply resize_same;[lia|exact X|].
   unfold ref,op,node,ev,PhysicalGuard.read,rd in *. cbn [evalExpr]. unfold rd in *. subst st. rewrite F0,E,V. reflexivity. }
 change ((word st (id (out q))=?1)=false). rewrite Clean,Y. destruct D0 as [Bad|D0];[discriminate|rewrite D0]. exact F.
Qed.
End PipelineDrobLd.
