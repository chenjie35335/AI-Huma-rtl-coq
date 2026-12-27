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

From Huma Require Import HumaDutMatchExtract.

From Huma Require Import HumaDutGprOpIqTree HumaDutGprOpIqRoute.
From Huma Require Import HumaDutPipelineProductSource HumaDutPipelineProductTrace
 HumaDutGprOpIqPacket.
Module PipelineProductPacket.
Import GprOpIqPacket PipelineProductSource.
Import MatchExtract GprOpIqTree GprOpIqRoute.
Definition fields u x a:=cut u 0 5=PipelineProductTrace.code_of x /\ cut u 114 3=bitSlice x 12 15 /\ cut u 117 1=0 /\
 cut u 126 1=1 /\ cut u 158 7=a.
Lemma transfer d st i u c a :
 observed d st -> (i<8)%nat -> 0<=a<2^7 -> PipelineProductSource.controls st i c a ->
 routed_packet st i u -> fields u c a.
Proof.
 intros H I B (A & X & W & E & R) (j & J & U & V & N & T).
 rewrite (GprOpIqRoute.forwarded _ _ H _ _ I J) in U,V,N,T.
 pose proof (well_bus _ I) as S.
 destruct (wires _ I) as (D & X0 & X3 & X7 & XW & XM & XP & XE & XR).
 rewrite low in U by lia. rewrite high in N,T by lia.
 unfold fields. 
 repeat apply conj.
 - rewrite <- A,U. exact (full _ _ _ 0 5 _ H S ltac:(lia) ltac:(lia) ltac:(lia) X0 ltac:(rewrite A;unfold PipelineProductTrace.code_of;destruct (PipelineProductTrace.mode c);lia)).
 - rewrite <- X,(mid _ _ 114 3 V ltac:(lia) ltac:(lia) ltac:(lia)).
   exact (full _ _ _ 114 3 _ H S ltac:(lia) ltac:(lia) ltac:(lia) X3 ltac:(rewrite X;exact (bitSlice_bounds 12 15 c))).
 - rewrite <- W,(mid _ _ 117 1 V ltac:(lia) ltac:(lia) ltac:(lia)).
   exact (full _ _ _ 117 1 _ H S ltac:(lia) ltac:(lia) ltac:(lia) XW ltac:(rewrite W;lia)).
 - rewrite N. rewrite <- E at 2. exact (full _ _ _ 129 1 _ H S ltac:(lia) ltac:(lia) ltac:(lia) XE ltac:(rewrite E;lia)).
 - rewrite <- R,T. exact (full _ _ _ 161 7 _ H S ltac:(lia) ltac:(lia) ltac:(lia) XR ltac:(rewrite R;exact B)).
Qed.
End PipelineProductPacket.
