From Coq Require Import List ZArith.
From Huma Require Import HumaDutStqDataPath HumaDutReadZero HumaDutArb HumaDutBus HumaDutStqDataSelect.
Import ListNotations StqDataPath ReadZero Arb Bus StqDataSelect.
Local Open Scope Z_scope.
Definition live_producers := [
  Producer None (Tap 282509 7 None 502 934) (Some (Tap 282510 32 None 621 717));
  Producer None (Tap 282533 7 None 503 38) (Some (Tap 282534 32 None 621 716));
  Producer None (Tap 282559 7 None 503 177) (Some (Tap 282560 32 None 621 715));
  Producer None (Tap 282585 7 None 503 316) (Some (Tap 282586 32 None 621 714));
  Producer (Some (Tap 34878 1 None 297 814)) (Tap 236648 7 None 849 676) None;
  Producer (Some (Tap 34877 1 None 297 808)) (Tap 236619 7 None 849 647) None;
  Producer (Some (Tap 34875 1 None 297 672)) (Tap 236590 7 None 849 618) (Some (Tap 324557 32 None 108 79));
  Producer (Some (Tap 34874 1 None 297 536)) (Tap 236532 7 None 849 560) (Some (Tap 324581 32 None 108 78));
  Producer (Some (Tap 34872 1 None 297 400)) (Tap 236503 7 None 849 531) (Some (Tap 324600 32 None 108 77));
  Producer (Some (Tap 34871 1 None 297 333)) (Tap 236474 7 None 849 502) (Some (Tap 56591 32 None 8 344));
  Producer (Some (Tap 34870 1 None 297 266)) (Tap 236445 7 None 849 473) (Some (Tap 56589 32 None 8 276));
  Producer (Some (Tap 34869 1 None 297 199)) (Tap 236416 7 None 849 444) (Some (Tap 56587 32 None 8 208));
  Producer (Some (Tap 34867 1 None 297 132)) (Tap 236387 7 None 849 415) (Some (Tap 56584 32 None 8 12));
  Producer (Some (Tap 34866 1 None 297 65)) (Tap 236358 7 None 849 386) (Some (Tap 56582 32 None 7 1166));
  Producer (Some (Tap 34865 1 None 296 1023)) (Tap 236329 7 None 849 357) (Some (Tap 56581 32 None 7 972));
  Producer (Some (Tap 34864 1 None 296 956)) (Tap 236300 7 None 849 328) (Some (Tap 56579 32 None 7 778));
  Producer (Some (Tap 34863 1 None 296 952)) (Tap 236271 7 None 849 299) (Some (Tap 56526 32 None 365 106));
  Producer (Some (Tap 34862 1 None 296 948)) (Tap 236880 7 None 849 908) (Some (Tap 56035 32 None 365 105));
  Producer (Some (Tap 34860 1 None 296 946)) (Tap 236851 7 None 849 879) (Some (Tap 55547 32 None 365 104));
  Producer (Some (Tap 34859 1 None 322 701)) (Tap 236920 7 None 849 948) (Some (Tap 56956 32 None 104 611));
  Producer (Some (Tap 34858 1 None 296 943)) (Tap 236793 7 None 849 821) (Some (Tap 55059 32 None 365 103));
  Producer (Some (Tap 34857 1 None 343 3)) (Tap 56752 79 (Some 33) 333 392) (Some (Tap 56752 79 (Some 47) 333 392));
  Producer (Some (Tap 34856 1 None 296 940)) (Tap 236735 7 None 849 763) (Some (Tap 54558 32 None 365 102));
  Producer (Some (Tap 34855 1 None 322 697)) (Tap 236907 7 None 849 935) (Some (Tap 56877 32 None 104 610));
  Producer (Some (Tap 34853 1 None 296 934)) (Tap 236677 7 None 849 705) (Some (Tap 53428 32 None 380 141));
  Producer (Some (Tap 34852 1 None 296 932)) (Tap 236561 7 None 849 589) (Some (Tap 54070 32 None 365 101));
  Producer (Some (Tap 34851 1 None 343 0)) (Tap 56669 79 (Some 33) 333 390) (Some (Tap 56669 79 (Some 47) 333 390))].
Lemma live_ok : Forall legal live_producers.
Proof. do 27 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]). constructor. Qed.
