From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutStqFastTypeQBDReady.

From Huma Require Import HumaDutLoadCore HumaDutReadRoute HumaDutCsrIrq HumaDutArbKill.
Import LoadLogic ReadZero StqFastTypeQBDReady.
From Huma Require Import HumaDutBus HumaDutGuard.
Import Bus.

From Huma Require Import HumaDutStqFastTypeQBWakeOlder HumaDutRobDoneTally HumaDutRobDoneOffers HumaDutRobDoneEnqueue.
Module StqFastTypeQBWakeWrite.
Import StqFastTypeQBWakeOlder.
Record circuit:=Row { permit:link; addr:link; fp:link; elim:link; ok:link; nz:link; any_:link; branch:link; clear:link }.
Definition rows:=[Row (L 235503 848 862) (L 235502 848 861) (L 235504 848 863) (L 235520 848 879) (L 222638 2 429) (L 222640 2 370) (L 222641 17 313) (L 222642 67 437) (L 222643 2 395);
Row (L 235538 848 897) (L 235537 848 896) (L 235539 848 898) (L 235555 848 914) (L 222645 2 644) (L 222646 2 582) (L 222647 18 3) (L 222648 67 457) (L 222649 2 610);
Row (L 235573 848 932) (L 235572 848 931) (L 235574 848 933) (L 235590 848 949) (L 222652 2 865) (L 222653 2 800) (L 222654 18 111) (L 222655 67 477) (L 222656 2 831);
Row (L 235608 848 967) (L 235607 848 966) (L 235609 848 968) (L 235625 848 984) (L 222658 2 1092) (L 222659 2 1024) (L 222660 19 12) (L 222662 67 497) (L 222663 2 1058);
Row (L 235643 848 1002) (L 235642 848 1001) (L 235644 848 1003) (L 235660 848 1019) (L 222665 2 1325) (L 222666 2 1254) (L 222667 19 120) (L 222668 67 517) (L 222669 2 1291);
Row (L 235678 848 1037) (L 235677 848 1036) (L 235679 848 1038) (L 235695 848 1054) (L 222671 3 164) (L 222673 3 90) (L 222674 20 27) (L 222675 67 537) (L 222676 3 130);
Row (L 235713 848 1072) (L 235712 848 1071) (L 235714 848 1073) (L 235730 848 1089) (L 222678 3 409) (L 222679 3 332) (L 222680 20 135) (L 222681 67 557) (L 222682 3 375)].
Definition row_ m:=nth m rows (Row z z z z z z z z z).
Lemma wires m : (m<7)%nat -> let x:=row_ m in
 id (permit x)=235503+35*Z.of_nat m /\ id (addr x)=235502+35*Z.of_nat m /\ id (elim x)=235520+35*Z.of_nat m /\
 atwidth (permit x) 1 /\ atwidth (addr x) 6 /\ atwidth (fp x) 1 /\ atwidth (elim x) 1 /\
 drives (ok x) 1 (la (RobTally.raw m) (op (permit x))) /\
 drives (nz x) 1 (VExprUniOp VUniOr (op (addr x))) /\
 drives (any_ x) 1 (VExprBinOp VBinLOr (op (nz x)) (op (fp x))) /\
 drives (branch x) 1 (la (op (ok x)) (op (any_ x))) /\
 drives (clear x) 1 (VExprUniOp VUniNot (op (elim x))) /\
 drives (dest m) 1 (la (op (branch x)) (op (clear x))).
Proof. intro I. do 7 (destruct m;[vm_compute;repeat split|]);lia. Qed.
Lemma written d st m :
 observed d st -> (m<7)%nat -> RobEnqueue.active st m ->
 flag st (235503+35*Z.of_nat m)=true -> word st (235502+35*Z.of_nat m)<>0 ->
 flag st (235520+35*Z.of_nat m)=false -> flag st (id (dest m))=true.
Proof.
 intros H M [I T] K U E.
 destruct (wires _ M) as (A&B&C&D&F&G&J&W&X&Y&Z&Q&S0).
 rewrite <-A in K. rewrite <-B in U. rewrite <-C in E.
 set (x:=row_ m) in *.
 pose proof (RobTally.offered _ _ H _ I) as O.
 rewrite (proj1 (proj1 (RobOffers.eligible _ _ H _ I T))) in O.
 pose proof (tap_bit _ _ H _ _ _ D) as P. rewrite K in P.
 assert (R:PhysicalGuard.read d st (id (ok x)) true).
 { apply (compute _ _ H _ _ _ _ _ _ W). unfold ev,RV.resize,RV.cast,op,node,la. cbn [evalExpr].
   unfold ev in O. cbn [evalExpr] in O. unfold PhysicalGuard.read in P. rewrite O,P. reflexivity. }
 assert (N:PhysicalGuard.read d st (id (nz x)) true).
 { apply (compute _ _ H _ _ _ _ _ _ X).
   destruct (PhysicalPc.get _ _ H _ _ _ _ F) as [V L].
   unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr]. unfold rd in L. rewrite L.
   set (u:=word st (id (addr x))) in *.
   assert (L0:u=Z.of_nat (Z.to_nat u)) by lia.
   assert (B0:(0<Z.to_nat u<64)%nat) by lia.
   rewrite L0. remember (Z.to_nat u) as g. destruct g;[lia|]. do 63 (destruct g;[reflexivity|]);lia. }
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ Y N (tap_bit _ _ H _ _ _ G)) as Z0.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ Z R Z0) as Z1.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ Q (tap_bit _ _ H _ _ _ J)) as Z2.
 rewrite E in Z2. exact (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H _ _ _ _ _ _ _ S0 Z1 Z2)).
Qed.
End StqFastTypeQBWakeWrite.
