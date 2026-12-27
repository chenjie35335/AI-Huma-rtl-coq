From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutBus HumaDutMatchExtract.
Import Bus MatchExtract.
From Huma Require Import HumaDutNpcDeepLdIqPrf HumaDutNpcDeepLdIqOperands HumaDutNpcDeepLdIqNetworks
 HumaDutNpcDeepRelay HumaDutRobDoneIssueData HumaDutReadZero HumaDutExLoadMux.
Module PipelineBranchPorts.
Import NpcDeepLdIqPrf.
Definition port (l:bool) := if l then 7%nat else 6%nat.
Definition value st l (b:bool) := if b then NpcDeepRelay.y st l else NpcDeepRelay.x st l.
Definition packet st l:=word st (RobIssueData.channel l).
Lemma read init env s k l (b:bool) :
 DutTrace.legal init env s k ->
 let st:=fst(s k) in
 let a:=cut (packet st l) (if b then 144 else 151) 7 in
 cut (packet st l) (if b then 124 else 125) 1=1 ->
 0<=a<128 /\ value st l b=(if a=?0 then 0 else NpcDeepLdIqNetworks.read st a).
Proof.
 intros L st a En.
 destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]].
 assert (P:(port l<8)%nat) by (destruct l;cbn [port];lia).
 assert (Y:value st l b=word st (ReadZero.id (outp (lane b (port l))))) by (destruct b,l;reflexivity).
 assert (A:a=tag st b (port l)) by (destruct b,l;reflexivity).
 assert (V:part st (lane b (port l)) (vbit b) 1=1) by (destruct b,l;exact En).
 split.
 - unfold a. destruct b;[exact (bitSlice_bounds 144 151 _)|exact (bitSlice_bounds 151 158 _)].
 - rewrite Y,A,(NpcDeepLdIqOperands.port _ _ H U _ _ P),(NpcDeepLdIqNetworks.port_data _ _ _ _ H P).
   unfold skip. fold st. rewrite V. reflexivity.
Qed.
End PipelineBranchPorts.
