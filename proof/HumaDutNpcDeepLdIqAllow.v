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
From Huma Require Import HumaDutEdge HumaDutLoadCore HumaDutReadZero.
From Huma Require Import HumaDutPipelineOccupancy HumaDutNpcDeepLdIqStage HumaDutNpcDeepLdIqReady
 HumaDutNpcDeepLdIqOcc.
From Huma Require Import HumaDutNpcDeepLdIqStay HumaDutNpcDeepLdIqMaskPins HumaDutPipelineCell.
Module NpcDeepLdIqAllow.
Import LoadLogic ReadZero PipelineOccupancy.
Lemma previous init env s j occ stay kept add we allow pass accepted reset :
 DutTrace.legal init env s (S j) ->
 atwidth we 1 ->
 ( atwidth occ 1 /\ atwidth stay 1 /\
 drives kept 1 (la (op occ) (op stay)) /\
 drives add 1 (VExprBinOp VBinLOr (op kept) (op we)) /\
 atwidth allow 1 /\ drives pass 1 (la (op add) (op enabled)) /\
 drives accepted 1 (la (op pass) (op allow)) /\
 drives reset 1 (ReadZero.keep 1 (op accepted)) /\
 saves occ 1 reset) ->
 flag (fst(s(S j))) (id occ)=true ->
 flag (fst(s j)) (id allow)=true.
Proof. intros L W D O. exact (proj1 (proj2 (proj1 (PipelineCell.step _ _ _ _ _ _ _ _ _ _ _ _ _ L W D) O))). Qed.

Import NpcDeepLdIqReady NpcDeepLdIqStage NpcDeepLdIqOcc.
Lemma undisturbed init env s a j i:DutTrace.legal init env s j -> (a<j)%nat -> (i<64)%nat ->
 (forall u,(a<u<j)%nat -> active (fst(s u)) i=false) ->
 live (fst(s j)) i=true -> flag (fst(s a)) (id (NpcDeepLdIqMaskPins.accept i))=true.
Proof.
 induction j as [|j IH];intros L A I W Y;[lia|].
 destruct (Nat.eq_dec j a) as [->|Z].
 - exact (previous init env s a _ _ _ _ _ _ _ _ _ L (proj1 (verified _ I)) (ports _ I) Y).
 - exact (IH (DutEdge.previous _ _ _ _ L) ltac:(lia) I ltac:(intros;apply W;lia)
    (proj1 (NpcDeepLdIqStay.retained _ _ _ _ _ L I Y (W j ltac:(lia))))).
Qed.
End NpcDeepLdIqAllow.
