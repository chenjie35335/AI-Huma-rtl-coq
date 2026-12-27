From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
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

From Huma Require Import HumaDutExAluEnable.
From Huma Require Import HumaDutExAluDispatch0 HumaDutExAluDispatch1 HumaDutExAluDispatch2
 HumaDutExAluDispatch3 HumaDutStqFastTypeQBHeldClass HumaDutStqFastTypeQBHeldDecode.
From Huma Require Import HumaDutStqFastTypeQBHeldSelectAlu HumaDutCsrNormalIssue.
From Huma Require Import HumaDutExAluDispatch4 HumaDutExAluDispatch5 HumaDutStqWrite
 HumaDutGprIqLayout HumaDutNpcDeepLdIqTicket HumaDutNpcDeepLdIqLong HumaDutStqFastTypeQBHeldSlow.
From Huma Require Import HumaDutPipelineProductClass HumaDutNpcDeepLdIqSerial.
Module PipelineSeipClass.
Import PipelineProductClass StqFastTypeQBHeldClass StqFastTypeQBHeldDecode ExAluEnable.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma fast u: (u<6)%nat -> flag st (StqFastTypeQBHeldSelectAlu.fire u)=true ->
 StqWrite.cut (word st (GprIqLayout.arg u)) 0 5=6 -> False.
Proof.
 intros U F X. destruct u as [|[|[|[|[|[|u]]]]]];try lia.
 - pose proof (proj2 (proj2 (alu _ _ H _ ExAluDispatch0.connection F))) as K.
   change (which st ExAluDispatch0.port=6) in X. rewrite X in K. discriminate.
 - pose proof (proj2 (proj2 (alu _ _ H _ ExAluDispatch1.connection F))) as K.
   change (which st ExAluDispatch1.port=6) in X. rewrite X in K. discriminate.
 - pose proof (proj2 (proj2 (alu _ _ H _ ExAluDispatch2.connection F))) as K.
   change (which st ExAluDispatch2.port=6) in X. rewrite X in K. discriminate.
 - pose proof (proj2 (proj2 (alu _ _ H _ ExAluDispatch3.connection F))) as K.
   change (which st ExAluDispatch3.port=6) in X. rewrite X in K. discriminate.
 - pose proof (proj2 (proj2 (alu _ _ H _ ExAluDispatch4.connection F))) as K.
   change (which st ExAluDispatch4.port=6) in X. rewrite X in K. discriminate.
 - pose proof (proj2 (proj2 (alu _ _ H _ ExAluDispatch5.connection F))) as K.
   change (which st ExAluDispatch5.port=6) in X. rewrite X in K. discriminate.
Qed.
End Circuit.
Theorem serial (s:nat->IFF) p n u q d : observed d (fst(s q)) -> (u<6)%nat ->
 StqWrite.cut (word (fst(s q)) (GprIqLayout.arg u)) 0 5=6 ->
 NpcDeepLdIqTicket.circuit s p n u q ->
 u=O /\ NpcDeepLdIqSerial.taken (fst(s p)).
Proof.
 intros H U X [[_ (_&_&_&F&_)]|[[S C]|[-> [J _]]]].
 - contradiction (fast _ _ H _ U F X).
 - exfalso. pose proof (proj1 C) as F. destruct u as [|[|[|[|u]]]];try contradiction.
   + exact (distinct _ _ H ExAluDispatch0.port (ReadZero.L 52740 402 350) (ReadZero.L 52741 509 439) 16384 6 ExAluDispatch0.connection
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) F ltac:(lia) X eq_refl).
   + exact (distinct _ _ H ExAluDispatch1.port (ReadZero.L 52791 419 716) (ReadZero.L 52792 509 756) 32768 6 ExAluDispatch1.connection
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) F ltac:(lia) X eq_refl).
   + exact (distinct _ _ H ExAluDispatch2.port (ReadZero.L 52827 442 289) (ReadZero.L 52828 509 1070) 16384 6 ExAluDispatch2.connection
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) F ltac:(lia) X eq_refl).
   + exact (distinct _ _ H ExAluDispatch3.port (ReadZero.L 52863 456 354) (ReadZero.L 52864 510 78) 32768 6 ExAluDispatch3.connection
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) F ltac:(lia) X eq_refl).
 - exact (conj eq_refl J).
Qed.
End PipelineSeipClass.
