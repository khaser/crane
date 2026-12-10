final class bool_ops_java {
  static final class Corelib_Init_Datatypes {}

  static final class Corelib_Init_Nat {}

  static final class CraneTestsJava_bool_ops_BoolOpsJava {
    static final class BoolOpsJava {
      static final boolean bool_true = true;
      static final boolean bool_false = false;

      static boolean my_negb(boolean b) {
        if ((b)) {
          return false;
        } else {
          return true;
        }
      }

      static boolean my_andb(boolean a, boolean b) {
        if ((a)) {
          return b;
        } else {
          return false;
        }
      }

      static boolean my_orb(boolean a, boolean b) {
        if ((a)) {
          return true;
        } else {
          return b;
        }
      }

      static boolean my_xorb(boolean a, boolean b) {
        if ((a)) {
          if ((b)) {
            return false;
          } else {
            return true;
          }
        } else {
          if ((b)) {
            return true;
          } else {
            return false;
          }
        }
      }

      static long if_nat(boolean b, long t, long f) {
        if ((b)) {
          return t;
        } else {
          return f;
        }
      }

      static boolean complex_bool(boolean a, boolean b, boolean c) {
        return my_orb(my_andb(a, b), my_andb(my_negb(a), c));
      }

      static boolean nat_eq(long x0, long x1) {
        return (x0 == x1);
      }

      static boolean nat_lt(long x0, long x1) {
        return (x0 < x1);
      }

      static boolean nat_le(long x0, long x1) {
        return (x0 <= x1);
      }

      static final boolean test_neg_t = my_negb(true);
      static final boolean test_neg_f = my_negb(false);
      static final boolean test_and_tt = my_andb(true, true);
      static final boolean test_and_tf = my_andb(true, false);
      static final boolean test_or_ff = my_orb(false, false);
      static final boolean test_or_ft = my_orb(false, true);
      static final boolean test_xor_tt = my_xorb(true, true);
      static final boolean test_xor_tf = my_xorb(true, false);
      static final long test_if_t =
          if_nat(true, (((((0L + 1L) + 1L) + 1L) + 1L) + 1L), (((0L + 1L) + 1L) + 1L));
      static final long test_if_f =
          if_nat(false, (((((0L + 1L) + 1L) + 1L) + 1L) + 1L), (((0L + 1L) + 1L) + 1L));
      static final boolean test_complex = complex_bool(true, false, true);
      static final boolean test_eq_tt =
          nat_eq((((((0L + 1L) + 1L) + 1L) + 1L) + 1L), (((((0L + 1L) + 1L) + 1L) + 1L) + 1L));
      static final boolean test_eq_tf =
          nat_eq((((((0L + 1L) + 1L) + 1L) + 1L) + 1L), (((0L + 1L) + 1L) + 1L));
      static final boolean test_lt =
          nat_lt((((0L + 1L) + 1L) + 1L), (((((0L + 1L) + 1L) + 1L) + 1L) + 1L));
    }
  }
}
