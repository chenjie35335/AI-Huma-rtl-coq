From Coq Require Import btauto.Btauto.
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
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutPtwNextHit HumaDutMatchFtqLogic HumaDutCapture HumaDutPrfEdge HumaDutCsrIrq.
From Huma Require Import HumaDutPipelineLoadHeldMmLlcOrigin HumaDutPipelineLoadHeldMmLlcLookupEdge
 HumaDutPipelineLoadHeldMmLlcBypass HumaDutPipelineLoadHeldMmLlcCompletion
 HumaDutPipelineLoadHeldMmLlcStage HumaDutPipelineLoadHeldMmLlcQueue HumaDutWalkNextBareTrace.
Module PipelineLoadHeldMmLlc.
Lemma lookup init env s k (L:DutTrace.legal init env s k) (P:(0<k)%nat):
 flag (fst(s k)) 268690=true -> word (fst(s k)) 268688=3 ->
 word (fst(s k)) 268685=0.
Proof.
 intros V M. destruct (PipelineLoadHeldMmLlcLookupEdge.origin _ _ _ _ L P V M) as (t&T&Y&X).
 rewrite X. exact (PipelineLoadHeldMmLlcOrigin.zero _ _ _ t (WalkOrigin.prefix _ _ _ _ t L ltac:(lia)) ltac:(lia) Y).
Qed.
Lemma event d st (H:observed d st):
 flag st 195890=true -> flag st 268690=true /\ word st 268688=3.
Proof.
 intro A.
 pose proof (CsrIrq.land _ _ H 195890 123 486 195808 195889 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit _ _ H 195808 120 209 ltac:(vm_compute;auto))
  (tap_bit _ _ H 195889 16 244 ltac:(vm_compute;auto))) as W195890.
 rewrite (ReadRoute.bit_value _ _ _ _ W195890),andb_true_iff in A. destruct A as [A P195890].
 pose proof (CsrIrq.land _ _ H 195808 120 209 195806 195807 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit _ _ H 195806 117 463 ltac:(vm_compute;auto))
  (tap_bit _ _ H 195807 111 579 ltac:(vm_compute;auto))) as W195808.
 rewrite (ReadRoute.bit_value _ _ _ _ W195808),andb_true_iff in A. destruct A as [A P195808].
 pose proof (CsrIrq.land _ _ H 195806 117 463 195805 195828 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit _ _ H 195805 111 531 ltac:(vm_compute;auto))
  (tap_bit _ _ H 195828 16 181 ltac:(vm_compute;auto))) as W195806.
 rewrite (ReadRoute.bit_value _ _ _ _ W195806),andb_true_iff in A. destruct A as [A P195806].
 pose proof (CsrIrq.land _ _ H 195805 111 531 195058 195119 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit _ _ H 195058 67 298 ltac:(vm_compute;auto))
  (tap_bit _ _ H 195119 107 74 ltac:(vm_compute;auto))) as W195805.
 rewrite (ReadRoute.bit_value _ _ _ _ W195805),andb_true_iff in A. destruct A as [A P195805].

 pose proof (PtwNext.land d st H 195058 67 298 (node 195057) (tap_expr 1 (Tap 268823 3 (Some 2) 872 145)) _ _
  ltac:(vm_compute;reflexivity) (tap_bit _ _ H 195057 16 413 ltac:(vm_compute;auto))
  (RobFlags.bit_at _ _ H (Tap 268823 3 (Some 2) 872 145) ltac:(vm_compute;repeat constructor;discriminate))) as X.
 rewrite (ReadRoute.bit_value _ _ _ _ X),andb_true_iff in A. destruct A as [A _].
 pose proof (CsrIrq.land _ _ H 195057 16 413 268690 268687 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit _ _ H 268690 872 12 ltac:(vm_compute;auto))
  (tap_bit _ _ H 268687 872 9 ltac:(vm_compute;auto))) as W195057.
 rewrite (ReadRoute.bit_value _ _ _ _ W195057),andb_true_iff in A. destruct A as [A P195057].

 pose proof (PtwHit.equal _ _ H 195889 16 244 2 (node 268688) (RV.lit 2 3) _ 3
   ltac:(vm_compute;reflexivity) (PhysicalPc.get _ _ H 268688 2 872 10 ltac:(vm_compute;auto)) ltac:(split;[lia|reflexivity])) as Y.
 rewrite (ReadRoute.bit_value _ _ _ _ Y),Z.eqb_eq in P195890. exact (conj A P195890).
Qed.
Theorem zero init env s k (L:DutTrace.legal init env s k) (P:(0<k)%nat):
 PipelineLoadHeldMmLlcStage.sources (fst(s k)).
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 split;[|split];intro A.
 - destruct (event _ _ H A) as [V M]. exact (lookup _ _ _ _ L P V M).
 - destruct (PipelineLoadHeldMmLlcBypass.origin _ _ _ _ L P A) as (t&T&V&M&X).
   rewrite X. exact (lookup _ _ _ _ (WalkOrigin.prefix _ _ _ _ t L ltac:(lia)) ltac:(lia) V M).
 - destruct (PipelineLoadHeldMmLlcCompletion.origin _ _ _ _ L P A) as (t&T&V&M&X).
   rewrite X. exact (lookup _ _ _ _ (WalkOrigin.prefix _ _ _ _ t L ltac:(lia)) ltac:(lia) V M).
Qed.
Theorem id_zero init env s k (L:DutTrace.legal init env s k) (P:(0<k)%nat):
 word (fst(s k)) 268598<>0 -> word (fst(s k)) 268608=0.
Proof.
 apply (PipelineLoadHeldMmLlcQueue.id_zero _ _ _ _ L P).
 intros j T. exact (zero _ _ _ _ (WalkOrigin.prefix _ _ _ _ j L ltac:(lia)) ltac:(lia)).
Qed.
End PipelineLoadHeldMmLlc.

