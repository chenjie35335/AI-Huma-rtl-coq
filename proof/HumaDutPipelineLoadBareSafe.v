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
Module PipelineLoadBareSafe.
Import NpcDeepLdIqLsuFault ReadZero NpcBankCheck NpcDeepLdEval NpcDeepLdIqLsuMark NpcDeepLdIqLsuDataPins.
Lemma forward init env s p q:
 DutTrace.legal init env s (S p) -> 0<=q<64 -> StqStaMode.direct (fst(s p))=true ->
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
 change ((word st (id (out q))=?1)=false). rewrite Clean,Y,(PipelineLoadBarePins.incoming _ st _ H D0 Q). exact F.
Qed.
Lemma safe init env s j n t m k q:
 DutTrace.legal init env s j -> WbRobGeneration.origin env s j n t m -> (S t<k<=j)%nat ->
 StqStaMode.direct (fst(s j))=true -> 0<=q<64 -> allocated (fst(s(S t))) q=true ->
 failed (fst(s k)) q=false.
Proof.
 induction k as [|k IH];intros L O T B Q A;[lia|].
 refine (forward _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S k) L ltac:(lia)) Q _ _).
 - rewrite (NpcDeepStaTlbStable.stable _ _ _ _ _ k _ L (proj1 O) ltac:(lia)). exact B.
 - destruct (Nat.eq_dec k (S t)) as [->|D];[left;exact A|right;exact (IH L O ltac:(lia) B Q A)].
Qed.
End PipelineLoadBareSafe.
