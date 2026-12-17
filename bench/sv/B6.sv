// B6 — see ../SPEC.md
class C; rand bit [15:0] x, y; rand bit [31:0] z;
  constraint c { z == 32'h6161; x * y == z; x < z; y < z; x < y; } endclass
module tb;

  initial begin
    C o = new;
    int n = 0, fail = 0, ok = 0;
    real acc = 0; int hist [4] = '{0, 0, 0, 0};
    void'($value$plusargs("n=%d", n));
    o.srandom(12345);
    for (int k = 0; k < n; k++) begin
      if (!o.randomize() || !(o.x == 97 && o.y == 257 && o.z == 32'h6161)) begin fail++; continue; end
      ok++; acc += real'(1);
      if (real'(1) < 4) hist[int'(1)]++;
    end
    $display("RESULT n=%0d fail=%0d ok=%0d mean=%f h0=%0d h1=%0d h2=%0d h3=%0d", n, fail, ok, ok ? acc / ok : 0.0, hist[0], hist[1], hist[2], hist[3]);
    $finish;
  end
endmodule
