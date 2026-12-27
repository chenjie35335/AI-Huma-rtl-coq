From Huma Require Import HumaDutResultCheck.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaNative HumaDutBus HumaDutPack HumaDutLdOwnerPins HumaDutExLoadAgPins
 HumaDutExLoadArray.
Import ReadZero Bus Pack LdOwnerPins ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval HumaDutNpcBankCheck.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutExLoadBank HumaDutReadBank HumaDutNpcDeepLdIqLsuResult.

From Huma Require Import HumaDutNpcDeepLdIqLsuDataPins HumaDutNpcDeepLdIqLsuDataGate HumaDutExLoadMux.
From Huma Require Import HumaDutNpcDeepLdIqLsuBank HumaDutNpcDeepLdEligible HumaDutPipelineLoadWordMux
 HumaDutGuard HumaDutLoadCore HumaDutNpcDeepLdKeep HumaDutLdOwnerRead.
From Huma Require Import HumaDutNpcDeepLdResponse HumaDutNpcDeepLdMask HumaDutNpcDeepLdWrite
 HumaDutNpcDeepLdIqLsuClean HumaDutPipelineLoadChannel HumaDutExLoadQueue
 HumaDutTrace HumaDutWbRobRetained HumaDutExLoadAgIssue HumaDutExLoadLast.
From Huma Require Import HumaDutNpcDeepLdIqS2Record HumaDutInput HumaDutRetire HumaDutMatchDecodeBus
 HumaDutExLoadResponse HumaDutReadRoute HumaDutPipelineLoadDevicePort HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState.
From Huma Require Import HumaDutEdge HumaNative HumaDutSelect. 
Import LoadLogic ExLoadMux NpcDeepLdEval NpcBankCheck Select.
From Huma Require Import HumaDutPipelineLoadHeldMmGates HumaDutPipelineLoadHeldMmLatch
 HumaDutPipelineLoadHeldMmBusy HumaDutPipelineLoadHeldMmDone HumaDutPipelineLoadHeldMmClock HumaDutStore.
From Huma Require Import HumaDutPipelineLoadHeldMmHistory HumaDutCapture.
Import NativeStore NpcDeepLdIqS2Record.
From Huma Require Import HumaDutPipelineLoadHeldMmBusGate HumaDutPipelineLoadHeldMmBusPriority HumaDutPipelineLoadHeldMmBusRaw.
Module PipelineLoadHeldMmBusId.
Import PipelineLoadHeldMmBusRaw.
Lemma handshake d st (H:observed d st):
 (flag st 194941=true -> word st 268598<>0 /\ flag st 268490=false) /\
 flag st 194942=flag st 268490 && flag st 194044.
Proof.
 assert (W268490:atwidth (L 268490 871 1227) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W194044:atwidth (L 194044 102 493) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194942:drives (L 194942 106 516) 1 (VExprBinOp VBinLAnd (node 268490) (node 194044))) by (vm_compute;reflexivity).
 assert (X194942:flag st 194942=flag st 268490 && flag st 194044).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D194942).
   pose proof (tap_bit _ _ H _ _ _ W268490) as T268490. cbv [id] in T268490. unfold PhysicalGuard.read in T268490.
   pose proof (tap_bit _ _ H _ _ _ W194044) as T194044. cbv [id] in T194044. unfold PhysicalGuard.read in T194044.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T268490,T194044. destruct (flag st 268490),(flag st 194044);reflexivity. }
 assert (W196247:atwidth (L 196247 16 448) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W194940:atwidth (L 194940 67 273) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194941:drives (L 194941 102 628) 1 (VExprBinOp VBinLAnd (node 196247) (node 194940))) by (vm_compute;reflexivity).
 assert (X194941:flag st 194941=flag st 196247 && flag st 194940).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D194941).
   pose proof (tap_bit _ _ H _ _ _ W196247) as T196247. cbv [id] in T196247. unfold PhysicalGuard.read in T196247.
   pose proof (tap_bit _ _ H _ _ _ W194940) as T194940. cbv [id] in T194940. unfold PhysicalGuard.read in T194940.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T196247,T194940. destruct (flag st 196247),(flag st 194940);reflexivity. }
 assert (W194938:atwidth (L 194938 16 260) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W194939:atwidth (L 194939 16 388) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D194940:drives (L 194940 67 273) 1 (VExprBinOp VBinLAnd (node 194938) (node 194939))) by (vm_compute;reflexivity).
 assert (X194940:flag st 194940=flag st 194938 && flag st 194939).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D194940).
   pose proof (tap_bit _ _ H _ _ _ W194938) as T194938. cbv [id] in T194938. unfold PhysicalGuard.read in T194938.
   pose proof (tap_bit _ _ H _ _ _ W194939) as T194939. cbv [id] in T194939. unfold PhysicalGuard.read in T194939.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T194938,T194939. destruct (flag st 194938),(flag st 194939);reflexivity. }
 assert (D194938:drives (L 194938 16 260) 1 (VExprUniOp VUniNot (node 268490))) by (vm_compute;reflexivity).
 assert (X194938:flag st 194938=negb (flag st 268490)).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D194938).
   pose proof (tap_bit _ _ H _ _ _ W268490) as T268490. cbv [id] in T268490. unfold PhysicalGuard.read in T268490.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T268490. destruct (flag st 268490);reflexivity. }
 assert (W268598:atwidth (L 268598 871 1335) 4) by (vm_compute;repeat constructor;discriminate).
 assert (D196247:drives (L 196247 16 448) 1 (VExprUniOp VUniOr (node 268598))) by (vm_compute;reflexivity).
 assert (X196247:flag st 196247=negb (word st 268598=?0)).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D196247).
   destruct (PhysicalPc.get _ _ H _ _ _ _ W268598) as [Q T]. cbv [id] in Q,T. unfold rd in T.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T. change (0<=word st 268598<16) in Q. remember (word st 268598) as q. assert (q=0 \/ q=1 \/ q=2 \/ q=3 \/ q=4 \/ q=5 \/ q=6 \/ q=7 \/ q=8 \/ q=9 \/ q=10 \/ q=11 \/ q=12 \/ q=13 \/ q=14 \/ q=15) as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]]]]]]] by lia; reflexivity. }
 rewrite X194942,X194941,X194940,X194938,X196247.
 clear - st. split;[|reflexivity].
 intro A. apply andb_prop in A as [A B]. apply andb_prop in B as [B _].
 split;[apply Z.eqb_neq;now apply negb_true_iff|now apply negb_true_iff].
Qed.
Definition llcid st:=word st 268598<>0 -> word st 268608=0.
Definition rawid st:=flag st 268490=true -> word st 268489=0.
Lemma carry init env s p:DutTrace.legal init env s p ->
 (forall k,(0<k<p)%nat -> llcid (fst(s k))) -> (0<p)%nat -> rawid (fst(s p)).
Proof.
 induction p as [|p IH];[lia|]. intros T Y P.
 pose proof (DutEdge.previous _ _ _ _ T) as L0.
 destruct checked as [_ [_ [_ [_ [B C]]]]].
 pose proof (step _ _ _ _ reg2 1 (RV.lit 1 1) 1 T ltac:(lia) C ltac:(intros;split;[lia|reflexivity])) as F.
 assert (W:atwidth (L 268608 871 1345) 4) by (vm_compute;repeat constructor;discriminate).
 pose proof (step _ _ _ _ reg1 4 (node 268608) (word (fst(s p)) 268608) T ltac:(lia) B (fun d H=>PhysicalPc.get _ _ H _ _ _ _ W)) as X.
 unfold rawid. unfold flag at 1. cbv [reg2 reg1 old id] in F,X. rewrite F,X.
 destruct (MatchDecodeBus.powered (env p)) eqn:R;[|discriminate].
 pose proof (PipelineLoadHeldMmHistory.positive _ _ _ _ L0 R) as E.
 destruct (flag (fst(s p)) 194941) eqn:V.
 - intros _. destruct (Frame.at_edge _ _ _ _ L0) as [d H]. apply (Y p ltac:(lia)).
   exact (proj1 (proj1 (handshake _ _ H) V)).
 - destruct (flag (fst(s p)) 194942);[discriminate|]. exact (IH L0 ltac:(intros;apply Y;lia) E).
Qed.
Lemma apart init env s p:DutTrace.legal init env s (S p) ->
 (forall k,(0<k<S p)%nat -> llcid (fst(s k))) ->
 flag (fst(s(S p))) 268382=true -> flag (fst(s(S p))) 268490=false.
Proof.
 intros L IDs A.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (Frame.at_edge _ _ _ _ K) as [d H].
 destruct (PipelineLoadHeldMmBusGate.wires _ _ H) as [_ [_ [_ [_ Accept]]]].
 pose proof (transfer _ _ _ _ _ 1 L ltac:(lia) checkedAcc) as X.
 change (word (fst(s(S p))) 268382=if MatchDecodeBus.powered (env p) then word (fst(s p)) 199071 else 0) in X.
 destruct checked as [_ [_ [_ [_ [_ C]]]]].
 pose proof (step _ _ _ _ reg2 1 (RV.lit 1 1) 1 L ltac:(lia) C ltac:(intros;split;[lia|reflexivity])) as F.
 cbv [reg2 old id] in F. unfold flag in A. rewrite X in A. unfold flag at 1. rewrite F.
 destruct (MatchDecodeBus.powered (env p)) eqn:R;[|reflexivity].
 pose proof (PipelineLoadHeldMmHistory.positive _ _ _ _ K R) as E.
 change (flag (fst(s p)) 199071=true) in A. rewrite Accept in A.
 destruct (PipelineLoadHeldMmBusPriority.exclude _ _ H A
    (carry _ _ _ _ K ltac:(intros;apply IDs;lia) E) (IDs p ltac:(lia))) as [Raw Empty].
 rewrite Empty. destruct (flag (fst(s p)) 194942);[reflexivity|exact Raw].
Qed.
End PipelineLoadHeldMmBusId.
