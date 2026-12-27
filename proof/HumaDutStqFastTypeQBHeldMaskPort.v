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
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutArbKill.

From Huma Require Import HumaDutExAluEnable HumaDutExMulDispatch HumaDutExMulIssue.
From Huma Require Import HumaDutArbKill HumaDutCsrIrq.
From Huma Require Import HumaDutStqFastTypeQBHeldFeedback HumaDutGprIqLayout.

From Huma Require Import HumaDutStqFastTypeQBHeldMaskEdge HumaDutStqFastTypeQBHeldStage
 HumaDutReadRoute.

From Huma Require Import HumaDutStqFastTypeQBHeldMaskGate HumaDutStqFastTypeQBHeldUnit0 HumaDutStqFastTypeQBHeldUnit1
 HumaDutStqFastTypeQBHeldUnit2 HumaDutStqFastTypeQBHeldUnit3 HumaDutCsrPathSerialLive.
Module StqFastTypeQBHeldMaskPort.
Import ReadZero ExAluEnable StqFastTypeQBHeldMaskEdge StqFastTypeQBHeldStage.
Definition fire l:=nth l [52741;52792;52828;52864] 0.
Definition held l:=nth l [52743;52794;52830;52866] 0.
Definition enable l:=nth l [52738;52789;52825;52861] 0.
Definition deps l:=nth l [236240;236704;236762;236820] 0.
Definition stage (s:nat->IFF) u k q :=
 flag (fst(s k)) (fire u)=true /\ (forall p,(k<p<q)%nat ->
 flag (fst(s p)) (fire u)=false /\ flag (fst(s p)) (held u)=true) /\
 flag (fst(s q)) (enable u)=true.
Definition wired l p a f t x m b :=
 setup p /\ holds p b /\ id (ExAluEnable.fire p)=fire l /\
 id (ExAluEnable.held p)=held l /\ id (ExAluEnable.en p)=enable l /\ id x=deps l /\
 ExMulDispatch.checked a /\ ExMulIssue.chosen (ExMulDispatch.pack a) (ExAluEnable.fire p) f t /\
 connected a f t x (GprIqLayout.arg l) /\ StqFastTypeQBHeldMaskGate.gate p x m.
Lemma all l : (l<4)%nat -> exists p a f t x m b, wired l p a f t x m b.
Proof.
 intro U. destruct l as [|[|[|[|l]]]];[| | | |lia].
 - exists StqFastTypeQBHeldUnit0.port,StqFastTypeQBHeldUnit0.path,StqFastTypeQBHeldUnit0.fresh,StqFastTypeQBHeldUnit0.old,(L 236240 849 268),(L 52732 59 112),(L 52742 365 111).
   destruct StqFastTypeQBHeldUnit0.wired as (V&H&_&A&B&_).
   split;[exact V|]. split;[exact H|]. split;[reflexivity|]. split;[reflexivity|].
   split;[reflexivity|]. split;[reflexivity|]. split;[exact A|]. split;[exact B|].
   vm_compute;repeat constructor;discriminate.
 - exists StqFastTypeQBHeldUnit1.port,StqFastTypeQBHeldUnit1.path,StqFastTypeQBHeldUnit1.fresh,StqFastTypeQBHeldUnit1.old,(L 236704 849 732),(L 52783 59 115),(L 52793 352 187).
   destruct StqFastTypeQBHeldUnit1.wired as (V&H&_&A&B&_).
   split;[exact V|]. split;[exact H|]. split;[reflexivity|]. split;[reflexivity|].
   split;[reflexivity|]. split;[reflexivity|]. split;[exact A|]. split;[exact B|].
   vm_compute;repeat constructor;discriminate.
 - exists StqFastTypeQBHeldUnit2.port,StqFastTypeQBHeldUnit2.path,StqFastTypeQBHeldUnit2.fresh,StqFastTypeQBHeldUnit2.old,(L 236762 849 790),(L 52819 59 117),(L 52829 365 119).
   destruct StqFastTypeQBHeldUnit2.wired as (V&H&_&A&B&_).
   split;[exact V|]. split;[exact H|]. split;[reflexivity|]. split;[reflexivity|].
   split;[reflexivity|]. split;[reflexivity|]. split;[exact A|]. split;[exact B|].
   vm_compute;repeat constructor;discriminate.
 - exists StqFastTypeQBHeldUnit3.port,StqFastTypeQBHeldUnit3.path,StqFastTypeQBHeldUnit3.fresh,StqFastTypeQBHeldUnit3.old,(L 236820 849 848),(L 52855 59 119),(L 52865 352 189).
   destruct StqFastTypeQBHeldUnit3.wired as (V&H&_&A&B&_).
   split;[exact V|]. split;[exact H|]. split;[reflexivity|]. split;[reflexivity|].
   split;[reflexivity|]. split;[reflexivity|]. split;[exact A|]. split;[exact B|].
   vm_compute;repeat constructor;discriminate.
Qed.
Lemma normal d st u p a f t x m b :
 observed d st -> wired u p a f t x m b ->
 (flag st (held u)=true \/ flag st (enable u)=true) ->
 flag st 89879=false /\ (flag st 236994=true ->
 Z.land (word st (deps u)) (word st 165934)=0).
Proof.
 intros H (Setup & [X Z] & _ & H0 & E0 & <- & _ & _ & _ & T & W & M) En.
 destruct Setup as (_&_&_&V&_&_&_&_&_&_&_&K&Y&G&A).
 assert (D:flag st (id (en p))=true).
 { destruct En as [En|En];[|now rewrite E0].
   rewrite <- H0 in En.
   exact (proj1 (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ Z (width_of _ _ _ A) X En)). }
 destruct (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ A (width_of _ _ _ Y) (width_of _ _ _ G) D) as [U0 U].
 split.
 - apply (CsrPathSerialLive.enabled _ _ H).
   exact (proj2 (StqFastTypeQBHeldFeedback.high _ _ H _ _ (L 53168 288 67) Y V ltac:(vm_compute;auto) U0)).
 - intro F. pose proof (ArbKill.conflict _ _ H _ _ _ T W M) as R.
   pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ K
      (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) R) as O.
   pose proof (ArbKill.invert _ _ H _ _ _ _ _ G O) as N.
   rewrite (ReadRoute.bit_value _ _ _ _ N),F,andb_true_l,negb_involutive,Z.eqb_eq in U. exact U.
Qed.
End StqFastTypeQBHeldMaskPort.
