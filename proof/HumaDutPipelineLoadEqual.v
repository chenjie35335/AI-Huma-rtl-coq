From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

Import Bus.

From Huma Require Import HumaDutNpcDeepLdIqLsuConsistent HumaDutNpcDeepLdIqLsuPriority
 HumaDutNpcDeepLdIqLsuMux HumaDutNpcDeepLdIqLsuDirect HumaDutExLoadQueue HumaDutReadZero HumaDutNpcDeepLdMask.
Module PipelineLoadEqual.
Import ReadZero ExLoadQueue NpcDeepLdIqLsuPriority NpcDeepLdIqLsuDirect.
Definition payload st r:=word st (id (immediate r)).
Definition different st q:=exists a b,In a (inputs st q) /\ In b (inputs st q) /\
 payload st a<>payload st b.
Lemma head st q cs a xs:filter (matches st q) (map NpcDeepLdMask.data cs)=a::xs ->
 fold_right (NpcDeepLdIqLsuMux.pick st q) 0 cs=payload st a.
Proof.
 induction cs as [|c cs IH];[discriminate|].
 cbn [map filter fold_right]. unfold NpcDeepLdIqLsuMux.pick at 1.
 change (matches st q (NpcDeepLdMask.data c)) with (NpcDeepLdIqLsuMux.selected st q c).
 destruct (NpcDeepLdIqLsuMux.selected st q c);[intros E;inversion E;reflexivity|exact IH].
Qed.
Theorem equal st q : (forall r,In r (inputs st q) -> take st r=true) ->
 (NpcDeepLdIqLsuConsistent.uniform st q <-> ~different st q).
Proof.
 intro T. split.
 - intros U (a&b&A&B&D). apply D.
   pose proof (eq_trans (U a A) (eq_sym (U b B))) as E.
   unfold response in E. rewrite (T a A),(T b B) in E. exact E.
 - intros N r R. unfold response. rewrite (T r R).
   destruct (inputs st q) as [|a xs] eqn:E;[contradiction|].
   unfold NpcDeepLdIqLsuMux.result. rewrite (head st q portset a xs E).
   destruct (Z.eq_dec (payload st r) (payload st a)) as [V|V];[exact V|].
   exfalso. apply N. exists r,a. rewrite E. auto with datatypes.
Qed.
End PipelineLoadEqual.
