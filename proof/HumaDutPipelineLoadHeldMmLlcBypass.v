From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExMulCapture HumaDutCapture HumaDutExLoadResponse
 HumaDutMatchDecodeBus.

From Huma Require Import HumaDutFrame HumaDutSelect HumaDutPack HumaDutPtwNext HumaDutMatchPipeEdge HumaDutMatchFtqLogic
 HumaDutRobFlags HumaDutReadTree HumaDutPtwNextDirect HumaDutNpcDeepIqBranch HumaDutExMulMask.
Import Frame Select Pack.
From Huma Require Import HumaDutPipelineLoadHeldMmLlcEntry HumaDutPipelineLoadHeldMmLlcTree HumaDutWbRobRetained.
Module PipelineLoadHeldMmLlcBypass.
Lemma origin init env s k (L:DutTrace.legal init env s k) (P:(0<k)%nat) (V:flag (fst(s k)) 195888=true) :
 exists t, (0<t<k)%nat /\ flag (fst(s t)) 268690=true /\ word (fst(s t)) 268688=3 /\ word (fst(s k)) 197696=word (fst(s t)) 268685.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (PipelineLoadHeldMmLlcTree.choose d _ H V) as (i&I&F&M&G).
 destruct (PipelineLoadHeldMmLlcEntry.origin _ _ _ _ i L P I F) as (t&T&X&Y&Z).
 exists t. rewrite Y in M. rewrite G,Z. exact (conj T (conj X (conj M eq_refl))).
Qed.
End PipelineLoadHeldMmLlcBypass.
