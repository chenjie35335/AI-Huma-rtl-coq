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

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.
From Huma Require Import HumaDutBus HumaDutTrace.
Import Bus.

From Huma Require Import HumaDutStqFastTypeQBDTag HumaDutStqWrite.

From Huma Require Import HumaDutStqFastTypeQBWakeWrite HumaDutStqFastTypeQBWakeConflict
 HumaDutGprPermitFlow HumaDutGprPositiveFlow HumaDutStateNextSource HumaDutStateNextInput
 HumaDutWbRobOwned HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutStqFastTypeQBWakeDemand.
Module StqFastTypeQBWakeStored.
Lemma writer init env s t m b :
 DutTrace.legal init env s (S t) -> (m<b<8)%nat -> RobEnqueue.active (fst(s(S t))) m ->
 let z:=WbRobOrdinary.packet s t m in
 StqWrite.cut z 108 1=1 -> StqWrite.cut z 174 6<>0 -> StqWrite.cut z 132 1=0 ->
 let st:=fst(s(S t)) in StqFastTypeQBWakeDemand.old st (StqFastTypeQBWakeDemand.entry b)=false ->
 StqFastTypeQBDTag.tag s (S t) b<>WbRobOwned.rename s t m.
Proof.
 intros L T A w E D M st O.
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 assert (I:(m<8)%nat) by lia.
 pose proof (GprPermitFlow.latchR _ _ _ _ _ L I) as P.
 pose proof (GprPositiveFlow.latchR _ _ _ _ _ GprPositiveFlow.Rd L I) as U.
 change (GprPermitFlow.wb (fst(s t)) m=1) in E. rewrite <-P in E.
 change (GprPositiveFlow.wb GprPositiveFlow.Rd (fst(s t)) m<>0) in D. rewrite <-U in D.
 pose proof (StateNextSource.hold _ _ _ _ _ L I) as R.
 assert (C:(word st (235505+35*Z.of_nat m),word st (235520+35*Z.of_nat m))=StateNextInput.old st m)
    by (do 8 (destruct m;[reflexivity|]);lia).
 fold st in R. rewrite R in C. change ((word st (235505+35*Z.of_nat m),word st (235520+35*Z.of_nat m))=(WbRobOwned.rename s t m,StqWrite.cut w 132 1)) in C.
 pose proof (f_equal fst C) as X. pose proof (f_equal snd C) as Y. cbn [fst snd] in X,Y. rewrite <-X. apply (StqFastTypeQBWakeConflict.collision d st _ _ H T O).
 apply (StqFastTypeQBWakeWrite.written d st m H ltac:(lia) A).
 - assert (Q:GprPermitFlow.ren m=235503+35*Z.of_nat m) by (do 8 (destruct m;[reflexivity|]);lia).
   change (StqWrite.cut (word st (GprPermitFlow.ren m)) 0 1=1) in E.
   rewrite Q,StqWrite.cut_zero in E by lia.
   destruct (StqFastTypeQBWakeWrite.wires m ltac:(lia)) as (F&_&_&B&_).
   pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ B)) as V. rewrite F in V.
   rewrite (Z.mod_small _ _ V) in E. unfold flag. rewrite E. reflexivity.
 - assert (Q:GprPositiveFlow.ren GprPositiveFlow.Rd m=235502+35*Z.of_nat m) by (do 8 (destruct m;[reflexivity|]);lia).
   change (StqWrite.cut (word st (GprPositiveFlow.ren GprPositiveFlow.Rd m)) 0 6<>0) in D.
   rewrite Q in D. intro X0. rewrite X0 in D. contradiction.
 - unfold flag. rewrite Y,M. reflexivity.
Qed.
End StqFastTypeQBWakeStored.
