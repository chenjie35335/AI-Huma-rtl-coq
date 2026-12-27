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

Import Bus.

From Huma Require Import HumaDutMatchExtract.

From Huma Require Import HumaDutGprOpIqTree HumaDutGprOpIqRoute.
From Huma Require Import HumaDutPipelineImmediateSource HumaDutPipelineImmediateTrace HumaDutCsrPathDispatch HumaDutGprOpIqPacket HumaDutCsrPathIq HumaDutCsrPathIqFf.
Module PipelineImmediatePacket.
Import GprOpIqPacket PipelineImmediateSource.
Import MatchExtract GprOpIqTree GprOpIqRoute.
Definition fields_for u x a b:=cut u 0 5=1 /\ cut u 114 3=PipelineImmediateTrace.fn x /\ cut u 107 7=bitSlice x 25 32 /\ cut u 117 1=0 /\
 cut u 118 1=Z.b2z (PipelineImmediateTrace.imm_bit x) /\ cut u 119 1=Z.b2z b /\
 cut u 126 1=1 /\ cut u 158 7=a.
Definition fields u x a := fields_for u x a (PipelineImmediateTrace.pc x).
Lemma transfer_flags d st i u c a b :
 observed d st -> (i<8)%nat -> 0<=a<2^7 -> PipelineImmediateSource.flags st i c a b ->
 routed_packet st i u -> fields_for u c a b.
Proof.
 intros H I B (A & X & Y & W & M & P & E & R) (j & J & U & V & N & T).
 rewrite (GprOpIqRoute.forwarded _ _ H _ _ I J) in U,V,N,T.
 pose proof (well_bus _ I) as S.
 destruct (wires _ I) as (D & X0 & X3 & X7 & XW & XM & XP & XE & XR).
 rewrite low in U by lia. rewrite high in N,T by lia.
 unfold fields_for. 
 repeat apply conj.
 - rewrite <- A,U. exact (full _ _ _ 0 5 _ H S ltac:(lia) ltac:(lia) ltac:(lia) X0 ltac:(rewrite A;lia)).
 - rewrite <- X,(mid _ _ 114 3 V ltac:(lia) ltac:(lia) ltac:(lia)).
   exact (full _ _ _ 114 3 _ H S ltac:(lia) ltac:(lia) ltac:(lia) X3 ltac:(rewrite X;apply PipelineImmediateTrace.bound)).
 - rewrite <- Y,(mid _ _ 107 7 V ltac:(lia) ltac:(lia) ltac:(lia)).
   exact (full _ _ _ 107 7 _ H S ltac:(lia) ltac:(lia) ltac:(lia) X7 ltac:(rewrite Y;exact (bitSlice_bounds 25 32 c))).
 - rewrite <- W,(mid _ _ 117 1 V ltac:(lia) ltac:(lia) ltac:(lia)).
   exact (full _ _ _ 117 1 _ H S ltac:(lia) ltac:(lia) ltac:(lia) XW ltac:(rewrite W;lia)).
 - rewrite (mid _ _ 118 1 V ltac:(lia) ltac:(lia) ltac:(lia)). rewrite <- M.
   exact (full _ _ _ 118 1 _ H S ltac:(lia) ltac:(lia) ltac:(lia) XM ltac:(rewrite M;destruct (PipelineImmediateTrace.imm_bit c);cbn;lia)).
 - rewrite <- P,(mid _ _ 119 1 V ltac:(lia) ltac:(lia) ltac:(lia)).
   exact (full _ _ _ 119 1 _ H S ltac:(lia) ltac:(lia) ltac:(lia) XP ltac:(rewrite P;destruct b;cbn;lia)).
 - rewrite N. rewrite <- E at 2. exact (full _ _ _ 129 1 _ H S ltac:(lia) ltac:(lia) ltac:(lia) XE ltac:(rewrite E;lia)).
 - rewrite <- R,T. exact (full _ _ _ 161 7 _ H S ltac:(lia) ltac:(lia) ltac:(lia) XR ltac:(rewrite R;exact B)).
Qed.
Lemma transfer d st i u c a :
 observed d st -> (i<8)%nat -> 0<=a<2^7 -> PipelineImmediateSource.controls st i c a ->
 routed_packet st i u -> fields u c a.
Proof. intros H I B [F _]. exact (transfer_flags _ _ _ _ _ _ _ H I B F). Qed.
Lemma immediate d st i u c a :
 observed d st -> (i<8)%nat -> PipelineImmediateSource.controls st i c a ->
 (exists j, owns st i j /\ CsrPathIq.same u (payload (word st (port j)))) ->
 PipelineImmediateTrace.supported c -> cut u 75 32=PipelineImmediateTrace.imm c.
Proof.
 intros H I [_ Val] (j&J&Q) K. specialize (Val K).
 specialize (Q CsrPathIqFf.Zimm). cbn [CsrPathIqFf.start CsrPathIqFf.width] in Q.
 rewrite (GprOpIqRoute.forwarded _ _ H _ _ I J),low in Q by lia.
 pose proof (proj1 (wires _ I)) as D.
 destruct (CsrPathDispatch.certify _ I) as (_&_&_&_&_&_&_&_&_&_&T&_).
 rewrite Q,<-Val. exact (full _ _ _ 75 32 _ H (well_bus _ I) ltac:(lia) ltac:(lia) ltac:(lia)
   T ltac:(rewrite Val;apply Z.mod_pos_bound;lia)).
Qed.
End PipelineImmediatePacket.
