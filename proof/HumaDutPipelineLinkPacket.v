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
From Huma Require Import HumaDutCsrPathDispatch HumaDutGprOpIqPacket HumaDutCsrPathIq
 HumaDutCsrPathIqFf.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutPipelineLinkLiteral HumaDutCsrPathFlow.
Module PipelineLinkPacket.
Import GprOpIqPacket MatchExtract GprOpIqTree GprOpIqRoute CsrPathFlow.
Theorem literal d st i u :
 observed d st -> (i<8)%nat -> (word st (ren Kind i)=1 \/ word st (ren Kind i)=2) ->
 LoadLogic.flag st (ReadZero.id (PipelineLinkLiteral.compact i))=false ->
 (exists j, owns st i j /\ CsrPathIq.same u (payload (word st (port j)))) ->
 cut u 75 32=4.
Proof.
 intros H I O R (j&J&Q).
 pose proof (PipelineLinkLiteral.select _ _ _ H I O) as Val. rewrite R in Val.
 specialize (Q CsrPathIqFf.Zimm). cbn [CsrPathIqFf.start CsrPathIqFf.width] in Q.
 rewrite (GprOpIqRoute.forwarded _ _ H _ _ I J),low in Q by lia.
 pose proof (proj1 (wires _ I)) as D.
 destruct (CsrPathDispatch.certify _ I) as (_&_&_&_&_&_&_&_&_&_&T&_).
 rewrite Q,<-Val. exact (full _ _ _ 75 32 _ H (well_bus _ I) ltac:(lia) ltac:(lia) ltac:(lia)
   T ltac:(rewrite Val;lia)).
Qed.
End PipelineLinkPacket.
